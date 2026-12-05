import OMAStatements.S_mo_427442

open OMA.S_mo_427442 MvPolynomial

namespace DerivationExample

variable (k : Type*) [Field k] [CharP k 2]

private noncomputable def D : Fin 3 → Der k :=
  ![pderiv 0, (X 1 : Algebra₂ k)^2 • pderiv 1, (X 0 * (X 1 : Algebra₂ k)^2) • pderiv 1]

private lemma bracket_smul_self (d : Der k) (a : Algebra₂ k) :
    ⁅d, a • d⁆ = d a • d := by
  apply Derivation.ext
  intro b
  simp [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

private lemma rel : Relations (D k) := by
  have h2 : (2 : Algebra₂ k) = 0 := CharP.cast_eq_zero (Algebra₂ k) 2
  have hn (i : Fin 2) : (X i : Algebra₂ k) ≠ 0 := X_ne_zero _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · have hh := congrArg (fun d : Der k => d (X 0)) hj
      simpa [D] using hh
    · have hh := congrArg (fun d : Der k => d (X 1)) hj
      simpa [D, Derivation.smul_apply, smul_eq_mul, hn] using hh
    · have hh := congrArg (fun d : Der k => d (X 1)) hj
      simpa [D, Derivation.smul_apply, smul_eq_mul, hn] using hh
  · apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [D, Derivation.commutator_apply, Derivation.smul_apply,
      smul_eq_mul, pderiv_pow, pderiv_X, Pi.single_apply, h2]
  · apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [D, Derivation.commutator_apply, Derivation.smul_apply,
      smul_eq_mul, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, h2]
  · apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [D, Derivation.commutator_apply, Derivation.smul_apply,
      smul_eq_mul, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, h2]
  · intro i j
    rw [bracket_smul_self, bracket_smul_self]
    fin_cases i <;> fin_cases j <;> simp [D, Derivation.smul_apply, smul_eq_mul,
      pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, h2]

private lemma notCoord : ¬ CoordinateTriple (D k) := by
  rintro ⟨e, he⟩
  have h := (he (X 1)).2.1
  have h' : (X 1 : Algebra₂ k)^2 * pderiv 1 (e (X 1)) = 1 := by
    simpa [D, Derivation.smul_apply, smul_eq_mul] using h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) h'
  simpa using this

end DerivationExample

open DerivationExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427442.main) := by
  intro h
  let k := ULift (ZMod 2)
  exact notCoord k ((h k (D k)).1 (rel k))
