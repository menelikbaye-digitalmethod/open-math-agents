import OMAStatements.S_mo_272570

/-!
Disproof of MathOverflow 272570 (local-to-global principle for twisted `GL₂(ℤ)`-equivalence of
binary quadratic forms).

Counterexample: `f₀(x, y) = x^2 + 82 y^2` and `g₀(x, y) = 2 x^2 + 41 y^2`, both primitive and
positive definite with non-square discriminant `-328`.
- For every odd prime `p`, `T = diag(2, 1)` has determinant `2 ∈ ℤ_[p]ˣ` and satisfies `(f₀)_T = g₀`.
- For `p = 2`, `T = ![![0, -41], ![1, 0]]` has determinant `41 ∈ ℤ_[2]ˣ` and satisfies `(f₀)_T = g₀`.
- Over `ℤ`, any `T ∈ GL₂(ℤ)` with `(f₀)_T = g₀` yields `u^2 + 82 w^2 = 2 * det T` at `(1, 0)`,
  which has no integer solutions for `det T = ±1`.
-/

namespace OMA.S_mo_272570_Disproof

open OMA.S_mo_272570

private def f0 : BinaryQuadraticForm := ⟨1, 0, 82⟩

private def g0 : BinaryQuadraticForm := ⟨2, 0, 41⟩

private lemma twistedEquiv_of_matrix {R : Type*} [CommRing R]
    {f g : BinaryQuadraticForm}
    (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : IsUnit A.det)
    (heq : ∀ x y : R,
      f.eval (A 0 0 * x + A 0 1 * y) (A 1 0 * x + A 1 1 * y) = A.det * g.eval x y) :
    f.TwistedEquiv R g := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hdet
  let T : Matrix.GeneralLinearGroup (Fin 2) R := hunit.unit
  refine ⟨T, fun x y => ?_⟩
  have hval : (T.val : Matrix (Fin 2) (Fin 2) R) = A := hunit.unit_spec
  have hTdet : ((T.det : Rˣ) : R) = A.det := by
    change T.val.det = A.det
    rw [hval]
  rw [BinaryQuadraticForm.twistedEval, hval, heq x y, ← hTdet, ← mul_assoc,
    Units.inv_mul, one_mul]

private lemma f0_g0_twistedEquiv_padic (p : ℕ) [hp : Fact p.Prime] :
    f0.TwistedEquiv ℤ_[p] g0 := by
  by_cases hp2 : p = 2
  · subst hp2
    let A : Matrix (Fin 2) (Fin 2) ℤ_[2] := ![![0, (-41 : ℤ_[2])], ![1, 0]]
    have hAdet : A.det = ((41 : ℕ) : ℤ_[2]) := by
      rw [Matrix.det_fin_two]
      simp [A]
    have hdet : IsUnit A.det := by
      rw [hAdet, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      decide
    refine twistedEquiv_of_matrix A hdet fun x y => ?_
    rw [hAdet]
    simp [f0, g0, A, BinaryQuadraticForm.eval]
    ring
  · let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := ![![2, 0], ![0, 1]]
    have hAdet : A.det = ((2 : ℕ) : ℤ_[p]) := by
      rw [Matrix.det_fin_two]
      simp [A]
    have hdet : IsUnit A.det := by
      rw [hAdet, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes hp.out Nat.prime_two).2 hp2
    refine twistedEquiv_of_matrix A hdet fun x y => ?_
    rw [hAdet]
    simp [f0, g0, A, BinaryQuadraticForm.eval]
    ring

private lemma f0_g0_not_twistedEquiv_int : ¬ f0.TwistedEquiv ℤ g0 := by
  rintro ⟨T, hT⟩
  have h10 := hT 1 0
  have hmul :
      f0.eval (T.val 0 0 * 1 + T.val 0 1 * 0) (T.val 1 0 * 1 + T.val 1 1 * 0) =
        (T.det : ℤ) * g0.eval 1 0 := by
    have hscaled := congrArg (fun z : ℤ => (T.det : ℤ) * z) h10
    rw [BinaryQuadraticForm.twistedEval, ← mul_assoc, Units.mul_inv, one_mul] at hscaled
    exact hscaled
  have hdet_unit : (T.det : ℤ) = 1 ∨ (T.det : ℤ) = -1 := Int.isUnit_iff.1 T.det.isUnit
  set d : ℤ := (T.det : ℤ)
  set u : ℤ := T.val 0 0
  set w : ℤ := T.val 1 0
  simp [f0, g0, BinaryQuadraticForm.eval] at hmul
  rcases hdet_unit with hdet | hdet
  · rw [hdet] at hmul
    have hw : w = 0 := by
      by_contra hw0
      have hw2 : 1 ≤ w ^ 2 := by
        rcases lt_or_gt_of_ne hw0 with hwneg | hwpos <;> nlinarith
      nlinarith
    rw [hw] at hmul
    have hu : u ≤ -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ 2 ≤ u := by omega
    rcases hu with h | h | h | h | h <;> nlinarith
  · rw [hdet] at hmul
    nlinarith

end OMA.S_mo_272570_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272570.main) := by
  intro h
  have hdisc : OMA.S_mo_272570_Disproof.f0.disc = OMA.S_mo_272570_Disproof.g0.disc := by
    decide
  have hnsq : ¬ IsSquare OMA.S_mo_272570_Disproof.f0.disc := by
    rintro ⟨k, hk⟩
    have hval : OMA.S_mo_272570_Disproof.f0.disc = -328 := by decide
    rw [hval] at hk
    nlinarith
  exact OMA.S_mo_272570_Disproof.f0_g0_not_twistedEquiv_int
    (h OMA.S_mo_272570_Disproof.f0 OMA.S_mo_272570_Disproof.g0 hdisc hnsq
      OMA.S_mo_272570_Disproof.f0_g0_twistedEquiv_padic)
