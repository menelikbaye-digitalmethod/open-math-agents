import OMAStatements.S_mo_136055

open Matrix

/-- The sign `+1` on the first `k` indices and `-1` on the others. -/
noncomputable def sgn136055 (n k : ℕ) (i : Fin n) : ℂ := if (i : ℕ) < k then 1 else -1

theorem sgn136055_sq (n k : ℕ) (i : Fin n) : sgn136055 n k i * sgn136055 n k i = 1 := by
  unfold sgn136055; split_ifs <;> norm_num

theorem D136055_sq (n k : ℕ) :
    diagonal (sgn136055 n k) * diagonal (sgn136055 n k) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact sgn136055_sq n k i

theorem det_conj136055 (n k : ℕ) (g : SpecialLinearGroup (Fin n) ℂ) :
    (diagonal (sgn136055 n k) * (g : Matrix (Fin n) (Fin n) ℂ) * diagonal (sgn136055 n k)).det
      = 1 := by
  rw [det_mul, det_mul, g.2, mul_one, ← det_mul, D136055_sq, det_one]

theorem conj_conj136055 (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    diagonal (sgn136055 n k) * (diagonal (sgn136055 n k) * A * diagonal (sgn136055 n k)) *
      diagonal (sgn136055 n k) = A := by
  rw [show diagonal (sgn136055 n k) * (diagonal (sgn136055 n k) * A *
      diagonal (sgn136055 n k)) * diagonal (sgn136055 n k) =
      (diagonal (sgn136055 n k) * diagonal (sgn136055 n k)) * A *
      (diagonal (sgn136055 n k) * diagonal (sgn136055 n k)) by
    simp only [Matrix.mul_assoc]]
  rw [D136055_sq, Matrix.one_mul, Matrix.mul_one]

theorem conj_mul136055 (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    diagonal (sgn136055 n k) * (A * B) * diagonal (sgn136055 n k) =
      diagonal (sgn136055 n k) * A * diagonal (sgn136055 n k) *
        (diagonal (sgn136055 n k) * B * diagonal (sgn136055 n k)) := by
  rw [show diagonal (sgn136055 n k) * A * diagonal (sgn136055 n k) *
      (diagonal (sgn136055 n k) * B * diagonal (sgn136055 n k)) =
      diagonal (sgn136055 n k) * A * (diagonal (sgn136055 n k) * diagonal (sgn136055 n k)) *
      B * diagonal (sgn136055 n k) by
    simp only [Matrix.mul_assoc]]
  rw [D136055_sq, Matrix.mul_one, Matrix.mul_assoc _ A]

/-- Conjugation by `D = diag(1, ..., 1, -1, ..., -1)`. -/
noncomputable def theta136055 (n k : ℕ) :
    SpecialLinearGroup (Fin n) ℂ ≃* SpecialLinearGroup (Fin n) ℂ where
  toFun g := ⟨diagonal (sgn136055 n k) * g * diagonal (sgn136055 n k), det_conj136055 n k g⟩
  invFun g := ⟨diagonal (sgn136055 n k) * g * diagonal (sgn136055 n k), det_conj136055 n k g⟩
  left_inv g := Subtype.ext (conj_conj136055 n k (g : Matrix (Fin n) (Fin n) ℂ))
  right_inv g := Subtype.ext (conj_conj136055 n k (g : Matrix (Fin n) (Fin n) ℂ))
  map_mul' a b := Subtype.ext
    (conj_mul136055 n k (a : Matrix (Fin n) (Fin n) ℂ) (b : Matrix (Fin n) (Fin n) ℂ))

theorem theta136055_apply (n k : ℕ) (g : SpecialLinearGroup (Fin n) ℂ) (i j : Fin n) :
    ((theta136055 n k g : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      sgn136055 n k i * sgn136055 n k j * (g : Matrix (Fin n) (Fin n) ℂ) i j := by
  change (diagonal (sgn136055 n k) * (g : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (sgn136055 n k) : Matrix (Fin n) (Fin n) ℂ) i j = _
  rw [mul_diagonal, diagonal_mul]
  ring

theorem fixed_iff136055 (n k : ℕ) (g : SpecialLinearGroup (Fin n) ℂ) :
    theta136055 n k g = g ↔ g ∈ OMA.S_mo_136055.blockH n k := by
  constructor
  · intro h i j hij
    have e := congrArg (fun x : SpecialLinearGroup (Fin n) ℂ => (x : Matrix _ _ ℂ) i j) h
    simp only [theta136055_apply] at e
    have hs : sgn136055 n k i * sgn136055 n k j = -1 := by
      unfold sgn136055; split_ifs <;> simp_all
    rw [hs] at e
    have : (2 : ℂ) * (g : Matrix _ _ ℂ) i j = 0 := by linear_combination -e
    simpa using this
  · intro h
    ext i j
    rw [theta136055_apply]
    by_cases hij : ((i : ℕ) < k ↔ (j : ℕ) < k)
    · have hs : sgn136055 n k i * sgn136055 n k j = 1 := by
        unfold sgn136055; split_ifs <;> simp_all
      rw [hs, one_mul]
    · rw [h i j hij, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_136055.main := by
  intro n k _ _
  refine ⟨theta136055 n k, fun g => rfl, ?_, ?_, ?_, ?_⟩
  · intro g
    ext i j
    rw [theta136055_apply, theta136055_apply, ← mul_assoc, mul_mul_mul_comm, sgn136055_sq,
      sgn136055_sq, one_mul, one_mul]
  · refine ⟨fun i j => MvPolynomial.C (sgn136055 n k i * sgn136055 n k j) *
      MvPolynomial.X (i, j), ?_⟩
    intro g i j
    rw [theta136055_apply]
    simp
  · intro g hg
    exact (fixed_iff136055 n k g).1 hg
  · intro g hg
    have hmem : g ∈ OMA.S_mo_136055.fixedSubgroup (theta136055 n k) :=
      (fixed_iff136055 n k g).2 hg
    exact Subgroup.le_normalizer hmem
