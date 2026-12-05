import OMAStatements.S_mo_284375

open Matrix MatrixGroups OMA.S_mo_284375

def mo284375_matrix {K : Type*} [Field K] {s b : K} (q : Q K (s ^ 2) b) :
    Matrix (Fin 2) (Fin 2) K :=
  !![q.re + s * q.imI, b * (q.imJ + s * q.imK);
    q.imJ - s * q.imK, q.re - s * q.imI]

def mo284375_quaternion {K : Type*} [Field K] (s b : K)
    (M : Matrix (Fin 2) (Fin 2) K) : Q K (s ^ 2) b :=
  ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
    (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩

theorem mo284375_matrix_det {K : Type*} [Field K] {s b : K} (q : Q K (s ^ 2) b) :
    (mo284375_matrix q).det = reducedNorm q := by
  rw [mo284375_matrix, Matrix.det_fin_two_of, reducedNorm]
  ring

theorem mo284375_matrix_mul {K : Type*} [Field K] {s b : K} (q r : Q K (s ^ 2) b) :
    mo284375_matrix (q * r) = mo284375_matrix q * mo284375_matrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mo284375_matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem mo284375_matrix_one {K : Type*} [Field K] (s b : K) :
    mo284375_matrix (1 : Q K (s ^ 2) b) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mo284375_matrix]

theorem mo284375_right {K : Type*} [Field K] [CharZero K] {s b : K}
    (hs : s ≠ 0) (hb : b ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    mo284375_matrix (mo284375_quaternion s b M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mo284375_matrix, mo284375_quaternion] <;>
    field_simp [hs, hb] <;> ring

theorem mo284375_left {K : Type*} [Field K] [CharZero K] {s b : K}
    (hs : s ≠ 0) (hb : b ≠ 0) (q : Q K (s ^ 2) b) :
    mo284375_quaternion s b (mo284375_matrix q) = q := by
  ext <;> simp [mo284375_matrix, mo284375_quaternion] <;>
    field_simp [hs, hb] <;> ring

theorem mo284375_split (K : Type*) [Field K] [CharZero K] (s b : K)
    (hs : s ≠ 0) (hb : b ≠ 0) (χ : Q K (s ^ 2) b → Kˣ) (hχ : IsCharacter χ)
    (q : Q K (s ^ 2) b) (hq : reducedNorm q = 1) : χ q = 1 := by
  have hinj : Function.Injective (mo284375_matrix (s := s) (b := b)) :=
    Function.LeftInverse.injective (mo284375_left hs hb)
  have hn (M : SL(2, K)) : reducedNorm (mo284375_quaternion s b M.1) = 1 := by
    rw [← mo284375_matrix_det, mo284375_right hs hb]
    exact M.2
  let φ : SL(2, K) →* Kˣ :=
    { toFun := fun M => χ (mo284375_quaternion s b M.1)
      map_one' := by
        have hone : mo284375_quaternion s b (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
          apply hinj
          rw [mo284375_right hs hb, mo284375_matrix_one]
        change χ (mo284375_quaternion s b 1) = 1
        rw [hone]
        exact hχ.1
      map_mul' := by
        intro M N
        have hmul : mo284375_quaternion s b (M.1 * N.1) =
            mo284375_quaternion s b M.1 * mo284375_quaternion s b N.1 := by
          apply hinj
          rw [mo284375_right hs hb, mo284375_matrix_mul, mo284375_right hs hb, mo284375_right hs hb]
        change χ (mo284375_quaternion s b (M.1 * N.1)) = _
        rw [hmul]
        exact hχ.2 _ _ (hn M) (hn N) }
  let M : SL(2, K) := ⟨mo284375_matrix q, (mo284375_matrix_det q).trans hq⟩
  have hcomm : M ∈ commutator SL(2, K) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : K)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top _
  have hM := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker φ hcomm)
  change χ (mo284375_quaternion s b (mo284375_matrix q)) = 1 at hM
  rwa [mo284375_left hs hb] at hM

theorem OMA.solution : type_of% @OMA.S_mo_284375.main := by
  refine ⟨mo284375_split, ?_⟩
  intro K _ _ a b ha hb L f χ ψ hψ hcompat q hq
  have hab (x : K) (hx : x ≠ 0) : f x ≠ 0 := (map_ne_zero f).mpr hx
  have hN : reducedNorm (extend f q) = 1 := by
    have he : reducedNorm (extend f q) = f (reducedNorm q) := by
      simp [reducedNorm, extend]
    rw [he, hq, map_one]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (f a) (n := 2) (by decide)
  have hs0 : s ≠ 0 := by
    intro h
    exact hab a ha (by simpa [h] using hs.symm)
  have htrivial : ∀ (z : L) (g : Q L z (f b) → Lˣ), z = s ^ 2 → IsCharacter g →
      ∀ (x : Q L z (f b)), reducedNorm x = 1 → g x = 1 := by
    intro z g hz
    subst z
    exact mo284375_split L s (f b) hs0 (hab b hb) g
  have heq := (hcompat q hq).trans (htrivial (f a) ψ hs.symm hψ _ hN)
  apply Units.ext
  apply f.injective
  exact congrArg Units.val heq
