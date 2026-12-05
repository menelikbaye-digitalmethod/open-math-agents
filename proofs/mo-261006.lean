import OMAStatements.S_mo_261006

/-!
Proof for mo-261006. For `n = 0` both groups are trivial. For `n ≥ 1` the scalar matrix
`i • 1` lies in the centre of the conjugate-transpose group and its square is `-1 ≠ 1`, while
every central element `z` of `Sp(2n, ℂ)` satisfies `z * z = 1`: commuting with the
symplectic shears `[[1, B], [0, 1]]` (`B` symmetric) and `[[1, 0], [1, 1]]` forces
`z = [[P, 0], [0, P]]` with `P` diagonal, and `z ∈ Sp` gives `P * Pᵀ = 1`.
-/

open Matrix

namespace OMA.P_mo_261006

theorem upper_mem {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : Bᵀ = B) :
    fromBlocks 1 B 0 1 ∈ symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    hB]
  simp

theorem lower_mem (n : ℕ) :
    fromBlocks 1 0 1 1 ∈ symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem central_sq {n : ℕ} (z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hz : z ∈ symplecticGroup (Fin n) ℂ)
    (hc : ∀ g ∈ symplecticGroup (Fin n) ℂ, g * z = z * g) : z * z = 1 := by
  obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, z = fromBlocks P Q R S :=
    ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
  have hU : ∀ B : Matrix (Fin n) (Fin n) ℂ, Bᵀ = B →
      B * R = 0 ∧ B * S = P * B ∧ R * B = 0 := by
    intro B hB
    have h := hc _ (upper_mem B hB)
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    obtain ⟨h1, h2, -, h4⟩ := h
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add] at h1 h2 h4
    refine ⟨?_, ?_, ?_⟩
    · simpa using h1
    · have := h2; rw [add_comm (P * B)] at this; exact add_left_cancel this
    · have := h4; rw [add_comm (R * B)] at this
      simpa using this.symm
  obtain ⟨hR, hS, -⟩ := hU 1 transpose_one
  simp only [Matrix.one_mul, Matrix.mul_one] at hR hS
  subst hR hS
  have hL := hc _ (lower_mem n)
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hL
  obtain ⟨hL1, -, -, -⟩ := hL
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add] at hL1
  have hQ : Q = 0 := by simpa using hL1.symm
  subst hQ
  -- `S` is diagonal, hence symmetric
  have hdiag : ∀ i j, i ≠ j → S i j = 0 := by
    intro i j hij
    have h := (hU (single i i 1) (by rw [transpose_single])).2.1
    have e := congrFun (congrFun h i) j
    have hji : j ≠ i := Ne.symm hij
    simpa [hji] using e
  have hsym : Sᵀ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [transpose_apply, hdiag j i (Ne.symm hij), hdiag i j hij]
  have hmem := (SymplecticGroup.mem_iff).1 hz
  rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hmem
  obtain ⟨-, -, h3, -⟩ := hmem
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, transpose_zero] at h3
  rw [hsym] at h3
  rw [fromBlocks_multiply]
  simp [h3, ← fromBlocks_one]

abbrev M (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ

theorem w_mem (n : ℕ) : (Complex.I • (1 : M n)) ∈ OMA.S_mo_261006.Herm n := by
  show (Complex.I • (1 : M n))ᴴ * J (Fin n) ℂ * (Complex.I • (1 : M n)) = J (Fin n) ℂ
  rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  simp

theorem w_central (n : ℕ) (a : OMA.S_mo_261006.Herm n) :
    a * ⟨_, w_mem n⟩ = ⟨_, w_mem n⟩ * a := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  show (a : M n) * (Complex.I • 1) = (Complex.I • 1) * (a : M n)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem w_sq (n : ℕ) (hn : n ≠ 0) :
    (⟨_, w_mem n⟩ : OMA.S_mo_261006.Herm n) * ⟨_, w_mem n⟩ ≠ 1 := by
  intro h
  have h' := congrArg Subtype.val h
  rw [Submonoid.coe_mul, Submonoid.coe_one] at h'
  change (Complex.I • (1 : M n)) * (Complex.I • (1 : M n)) = 1 at h'
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I] at h'
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have e := congrFun (congrFun h' (Sum.inl i0)) (Sum.inl i0)
  norm_num at e

theorem no_iso (n : ℕ) (hn : n ≠ 0)
    (e : OMA.S_mo_261006.Sp n ≃* OMA.S_mo_261006.Herm n) : False := by
  obtain ⟨z, hz⟩ : ∃ z, z = e.symm ⟨_, w_mem n⟩ := ⟨_, rfl⟩
  have zc : ∀ g ∈ symplecticGroup (Fin n) ℂ, g * (z : M n) = (z : M n) * g := by
    intro g hg
    have : (⟨g, hg⟩ : OMA.S_mo_261006.Sp n) * z = z * ⟨g, hg⟩ := by
      apply e.injective
      rw [map_mul, map_mul, hz, MulEquiv.apply_symm_apply]
      exact w_central n _
    exact congrArg Subtype.val this
  have hzz : (z : M n) * (z : M n) = 1 := central_sq (z : M n) z.2 zc
  have h1 : z * z = 1 := Subtype.ext hzz
  apply w_sq n hn
  have := congrArg e h1
  rwa [map_mul, hz, MulEquiv.apply_symm_apply, map_one] at this

end OMA.P_mo_261006

open OMA.P_mo_261006 in
theorem OMA.solution : type_of% @OMA.S_mo_261006.main := by
  intro n
  constructor
  · rintro ⟨e⟩
    by_contra hn
    exact no_iso n hn e
  · rintro rfl
    have : Unique (OMA.S_mo_261006.Sp 0) :=
      { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
    have : Unique (OMA.S_mo_261006.Herm 0) :=
      { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
    exact ⟨MulEquiv.ofUnique⟩
