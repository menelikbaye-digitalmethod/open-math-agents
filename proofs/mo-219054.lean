import OMAStatements.S_mo_219054

/-!
Proof. Take n = m = 2 and the embedding i with i(y_0) = x_0 + x_1 and i(y_1) = x_0 x_1. Both
polynomials have degree at most one in each variable. The substitution is injective on polynomials
because the elementary symmetric polynomials are algebraically independent
(`MvPolynomial.esymmAlgHom_injective`), so it extends to the fraction fields.

x_0 is algebraic over L: it is a root of T^2 - (x_0 + x_1) T + x_0 x_1, whose coefficients are
in L.

x_0 is not in L: otherwise x_0 φ(q) = φ(p) for polynomials p, q with q ≠ 0, where φ is the
substitution. Swapping x_0 and x_1 fixes φ(p) and φ(q), so x_1 φ(q) = φ(p) as well. Then
(x_0 - x_1) φ(q) = 0, which is impossible.
-/

open MvPolynomial

/-- The two generators: `x₀ + x₁` and `x₀ x₁`. -/
noncomputable def gpoly : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 + X 1, X 0 * X 1]

/-- The substitution `y₀ ↦ x₀ + x₁`, `y₁ ↦ x₀ x₁`. -/
noncomputable def phi : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval gpoly

theorem gpoly_eq_esymm (k : Fin 2) : gpoly k = esymm (Fin 2) ℂ (k + 1) := by
  fin_cases k
  · simp [gpoly, esymm_one, Fin.sum_univ_two]
  · have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
    simp [gpoly, esymm, h2, Fin.prod_univ_two]

theorem phi_injective : Function.Injective phi := by
  have h := esymmAlgHom_injective (σ := Fin 2) ℂ (n := 2) (by simp)
  intro p q hpq
  apply h
  apply Subtype.ext
  rw [esymmAlgHom_apply, esymmAlgHom_apply]
  have e : (fun i : Fin 2 => esymm (Fin 2) ℂ (i + 1)) = gpoly :=
    funext fun k => (gpoly_eq_esymm k).symm
  rw [e]
  exact hpq

theorem swap_phi (p : MvPolynomial (Fin 2) ℂ) :
    rename (Equiv.swap (0 : Fin 2) 1) (phi p) = phi p := by
  have h : (rename (Equiv.swap (0 : Fin 2) 1)).comp phi = phi := by
    apply MvPolynomial.algHom_ext
    intro k
    fin_cases k <;> simp [phi, gpoly, add_comm, mul_comm]
  exact AlgHom.congr_fun h p

theorem gpoly_multilinear (k : Fin 2) : OMA.S_mo_219054.IsMultilinear (gpoly k) := by
  intro j
  fin_cases k
  · show degreeOf j (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ≤ 1
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_) <;>
      (rw [degreeOf_X]; split_ifs <;> simp)
  · show degreeOf j (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ≤ 1
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_X]
    fin_cases j <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_219054.main := by
  intro H
  have hinj : Function.Injective ((IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ)
      (FractionRing (MvPolynomial (Fin 2) ℂ))).comp phi) :=
    (IsFractionRing.injective _ _).comp phi_injective
  obtain ⟨i, hi⟩ : ∃ i : FractionRing (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ]
      FractionRing (MvPolynomial (Fin 2) ℂ), ∀ p : MvPolynomial (Fin 2) ℂ,
      i (algebraMap _ _ p) = algebraMap _ _ (phi p) :=
    ⟨IsFractionRing.liftAlgHom hinj, fun p => by
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl⟩
  have hyp : ∀ k : Fin 2, ∃ f : MvPolynomial (Fin 2) ℂ, OMA.S_mo_219054.IsMultilinear f ∧
      i (algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X k)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) f :=
    fun k => ⟨gpoly k, gpoly_multilinear k, by rw [hi]; simp [phi]⟩
  have hs : algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 0) +
      algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 1) ∈
      i.fieldRange :=
    AlgHom.mem_fieldRange.mpr
      ⟨algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 0), by
        rw [hi]; simp [phi, gpoly]⟩
  have hp : algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 0) *
      algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 1) ∈
      i.fieldRange :=
    AlgHom.mem_fieldRange.mpr
      ⟨algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 1), by
        rw [hi]; simp [phi, gpoly]⟩
  have halg : IsAlgebraic i.fieldRange
      (algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) (X 0)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, hs⟩ * Polynomial.X + Polynomial.C ⟨_, hp⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun r => r.coeff 2) h
      simp at this
    · simp
      ring
  obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.mp (H 2 2 i hyp _ halg)
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) ℂ) z
  rw [map_div₀, hi, hi] at hz
  have hq0 : phi q ≠ 0 := fun h =>
    (nonZeroDivisors.ne_zero hq) (phi_injective (h.trans (map_zero phi).symm))
  have hq0' : algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
      (phi q) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0
  rw [div_eq_iff hq0', ← map_mul] at hz
  have e1 : phi p = X 0 * phi q := IsFractionRing.injective _ _ hz
  have e2 := congrArg (rename (Equiv.swap (0 : Fin 2) 1)) e1
  rw [swap_phi, map_mul, swap_phi, rename_X, Equiv.swap_apply_left] at e2
  have e3 : (X 0 - X 1) * phi q = 0 := by rw [sub_mul, ← e1, ← e2, sub_self]
  rcases mul_eq_zero.mp e3 with h | h
  · have h01 : (X 0 : MvPolynomial (Fin 2) ℂ) = X 1 := sub_eq_zero.mp h
    exact absurd (X_injective h01) (by decide)
  · exact hq0 h
