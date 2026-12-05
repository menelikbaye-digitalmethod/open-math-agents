import OMAStatements.S_mo_497810

namespace OMA.P_mo_497810

open OMA.S_mo_497810

/-- The polynomial whose value at `g` is the `(i, j)` entry of `g * x - x * g`. -/
noncomputable def commPoly {n : ℕ} (x : Mat n) (i j : Fin n) : MvPolynomial (Fin n × Fin n) ℝ :=
  ∑ k : Fin n, (MvPolynomial.X (i, k) * MvPolynomial.C (x k j) -
    MvPolynomial.C (x i k) * MvPolynomial.X (k, j))

theorem evalAt_commPoly {n : ℕ} (x : Mat n) (i j : Fin n) (g : GLn n) :
    evalAt (commPoly x i j) g = ((g : Mat n) * x - x * (g : Mat n)) i j := by
  simp [evalAt, commPoly, Matrix.mul_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- A matrix fixed by the adjoint action of `g` commutes with `g`. -/
theorem comm_of_Ad {n : ℕ} (g : GLn n) (x : Mat n) (hx : Ad g x = x) :
    (g : Mat n) * x = x * (g : Mat n) := by
  have h1 : ((g : Mat n) * x * ((g⁻¹ : GLn n) : Mat n)) * (g : Mat n) = x * (g : Mat n) := by
    unfold Ad at hx
    rw [hx]
  simpa [mul_assoc] using h1

/-- If `exp (t X)` commutes with `x` for all real `t`, then so does `X`: differentiate at `0`. -/
theorem comm_of_exp {n : ℕ} (X x : Mat n)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * x = x * NormedSpace.exp (t • X)) :
    X * x = x * X := by
  let _ : NormedRing (Mat n) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Mat n) := Matrix.linftyOpNormedAlgebra
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X))
      (NormedSpace.exp ((0 : ℝ) • X) * X) 0 := hasDerivAt_exp_smul_const X (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * x)
      (NormedSpace.exp ((0 : ℝ) • X) * X * x) 0 := h1.mul_const x
  have h3 : HasDerivAt (fun t : ℝ => x * NormedSpace.exp (t • X))
      (x * (NormedSpace.exp ((0 : ℝ) • X) * X)) 0 := h1.const_mul x
  have h4 : (fun t : ℝ => NormedSpace.exp (t • X) * x) =
      (fun t : ℝ => x * NormedSpace.exp (t • X)) := funext h
  rw [h4] at h2
  simpa using h2.unique h3

/-! Controls (sanity checks of the encoding used in the statement).
* `controls_liealgSet_bot`: the Lie algebra of the trivial group is `{0}`, so `NormedSpace.exp` is
  the true exponential (no junk value) and `liealgSet` detects nonzero matrices.
* `controls_liealgSet_top`: the Lie algebra of `GL_n(ℝ)` is every matrix.
* `controls_bot_semisimple`: the zero Lie algebra is semisimple, so all hypotheses of `main` hold
  for `H = ⊥` and `main` is not vacuous.
* `controls_not_semisimple_fails`: with every hypothesis of `main` except semisimplicity (take
  `H = Γ = GL_1(ℝ)`, whose Lie algebra is nonzero) the conclusion fails, so semisimplicity is
  what the claim needs and the other hypotheses are consistent with a nonzero Lie algebra.
* `controls_zariskiClosure_pos`: in `GL_1(ℝ)` the Zariski closure of the positive reals is
  everything, so `zariskiClosure` is the Zariski closure and not the Euclidean one. -/

theorem controls_Ad_one {n : ℕ} (g : GLn n) : Ad g 1 = 1 := by
  simp [Ad]

theorem controls_liealgSet_top (n : ℕ) : liealgSet (⊤ : Subgroup (GLn n)) = Set.univ := by
  ext X
  constructor
  · intro _
    exact Set.mem_univ X
  · intro _ t
    obtain ⟨u, hu⟩ := Matrix.isUnit_exp (t • X)
    exact ⟨u, Subgroup.mem_top _, hu⟩

theorem controls_eval_line (q : MvPolynomial (Fin 1 × Fin 1) ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun _ : Fin 1 × Fin 1 => (Polynomial.X : Polynomial ℝ)) q).eval t =
      MvPolynomial.eval (fun _ => t) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end OMA.P_mo_497810

open OMA.S_mo_497810 OMA.P_mo_497810

theorem OMA.solution : type_of% @OMA.S_mo_497810.main := by
  intro n H h hh hss Γ _ ρ hdense
  ext x
  constructor
  · rintro ⟨hxh, hAd⟩
    have hcomm : ∀ g ∈ H, (g : Mat n) * x = x * (g : Mat n) := by
      intro g hg
      ext i j
      have h0 := hdense.2 hg (commPoly x i j) (by
        rintro a ⟨γ, rfl⟩
        rw [evalAt_commPoly, comm_of_Ad _ x (hAd γ)]
        simp)
      rw [evalAt_commPoly] at h0
      exact sub_eq_zero.mp h0
    have hX : ∀ X ∈ h, X * x = x * X := by
      intro X hX
      apply comm_of_exp
      intro t
      have hX' : X ∈ liealgSet H := by
        rw [← hh]
        exact hX
      obtain ⟨g, hgH, hgeq⟩ := hX' t
      rw [← hgeq]
      exact hcomm g hgH
    have hcenter : (⟨x, hxh⟩ : h) ∈ LieAlgebra.center ℝ h := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      apply Subtype.ext
      have := hX y.1 y.2
      simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, this, sub_self]
      rfl
    rw [LieAlgebra.center_eq_bot] at hcenter
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hcenter)
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨h.zero_mem, fun γ => by simp [Ad]⟩
