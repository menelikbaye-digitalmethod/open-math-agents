import OMAStatements.S_mo_334834

/-!
Counterexample: `K = ℍ[ℚ]` (center `ℚ`), `V = K²`, and `E = ℚ[X] ≅ ℚ(ζ₅)` where `X` is right
multiplication by an explicit quaternion matrix with `X⁴ + X³ + X² + X + 1 = 0`. If `E` came from
`End_L(W)` for a commutative `L ⊆ K`, the matrix `C` of `X` in a suitable basis would have entries
in the commutative field `L` and satisfy `Φ₅(C) = 0`; Cayley-Hamilton then produces an element `w`
of `L` with `w² = 5`, impossible in `ℍ[ℚ]`.
-/

open Polynomial Quaternion

namespace OMA.P_mo_334834

private abbrev H := Quaternion ℚ
private abbrev V := Fin 2 → H

/-- Right multiplication by a matrix, a left `H`-linear endomorphism of `H²`. -/
private def rightMul (M : Matrix (Fin 2) (Fin 2) H) : Module.End H V where
  toFun v := Matrix.vecMul v M
  map_add' v w := Matrix.add_vecMul M v w
  map_smul' c v := Matrix.smul_vecMul c v M

private lemma rightMul_apply (M : Matrix (Fin 2) (Fin 2) H) (v : V) :
    rightMul M v = Matrix.vecMul v M := rfl

private lemma rightMul_mul (A B : Matrix (Fin 2) (Fin 2) H) :
    rightMul (A * B) = rightMul B * rightMul A :=
  LinearMap.ext fun v => (Matrix.vecMul_vecMul v A B).symm

private def qq (a b c d : ℚ) : H := ⟨a, b, c, d⟩
@[simp] private lemma qq_re (a b c d : ℚ) : (qq a b c d).re = a := rfl
@[simp] private lemma qq_imI (a b c d : ℚ) : (qq a b c d).imI = b := rfl
@[simp] private lemma qq_imJ (a b c d : ℚ) : (qq a b c d).imJ = c := rfl
@[simp] private lemma qq_imK (a b c d : ℚ) : (qq a b c d).imK = d := rfl
private def Xm : Matrix (Fin 2) (Fin 2) (H) :=
  !![qq 0 (1/2) (1/2) 0, qq (1/2) (1/2) 0 0; qq (1/2) (1/2) 0 0, qq (-1/2) 0 (1/2) 0]
private def X2 : Matrix (Fin 2) (Fin 2) (H) :=
  !![qq (-1/2) (1/2) 0 0, qq (-1/2) 0 (1/2) 0; qq (-1/2) 0 (1/2) 0, qq 0 (1/2) (-1/2) 0]
private def X3 : Matrix (Fin 2) (Fin 2) (H) :=
  !![qq (-1/2) (-1/2) 0 0, qq (-1/2) 0 (-1/2) 0; qq (-1/2) 0 (-1/2) 0, qq 0 (-1/2) (1/2) 0]
private def X4 : Matrix (Fin 2) (Fin 2) (H) :=
  !![qq 0 (-1/2) (-1/2) 0, qq (1/2) (-1/2) 0 0; qq (1/2) (-1/2) 0 0, qq (-1/2) 0 (-1/2) 0]
private lemma hX2 : Xm * Xm = X2 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Xm, X2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
private lemma hX3 : X2 * Xm = X3 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Xm, X2, X3, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
private lemma hX4 : X3 * Xm = X4 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Xm, X3, X4, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
private lemma Xm_cyc : ∑ i ∈ Finset.range 5, Xm ^ i = 0 := by
  have e2 : Xm ^ 2 = X2 := by rw [pow_two, hX2]
  have e3 : Xm ^ 3 = X3 := by rw [pow_succ, e2, hX3]
  have e4 : Xm ^ 4 = X4 := by rw [pow_succ, e3, hX4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, e2, e3, e4]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Xm, X2, X3, X4] <;> norm_num

private instance fact_irr : Fact (Irreducible (cyclotomic 5 ℚ)) :=
  ⟨cyclotomic.irreducible_rat (by norm_num)⟩

private lemma cyc_eq : cyclotomic 5 ℚ = ∑ i ∈ Finset.range 5, (X : ℚ[X]) ^ i := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact cyclotomic_prime ℚ 5

private noncomputable def Ψ₀ : ℚ[X] →+* Module.End H V where
  toFun q := rightMul (aeval Xm q)
  map_one' := LinearMap.ext fun v => by simp [rightMul_apply]
  map_mul' a b := by
    change rightMul (aeval Xm (a * b)) = rightMul (aeval Xm a) * rightMul (aeval Xm b)
    rw [mul_comm a b, map_mul, rightMul_mul]
  map_zero' := LinearMap.ext fun v => by simp [rightMul_apply]
  map_add' a b := LinearMap.ext fun v => by simp [rightMul_apply, Matrix.vecMul_add]

private lemma Ψ₀_cyc : Ψ₀ (cyclotomic 5 ℚ) = 0 := by
  change rightMul (aeval Xm (cyclotomic 5 ℚ)) = 0
  rw [cyc_eq]
  simp only [map_sum, map_pow, aeval_X, Xm_cyc]
  exact LinearMap.ext fun v => by simp [rightMul_apply]

private noncomputable def Φ : AdjoinRoot (cyclotomic 5 ℚ) →+* Module.End H V :=
  Ideal.Quotient.lift _ Ψ₀ fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, Ψ₀_cyc, mul_zero]

private lemma Φ_mk (q : ℚ[X]) : Φ (AdjoinRoot.mk _ q) = rightMul (aeval Xm q) :=
  Ideal.Quotient.lift_mk _ _ _

private lemma Φ_root : Φ (AdjoinRoot.root _) = rightMul Xm := by
  rw [AdjoinRoot.root, Φ_mk, aeval_X]

private lemma cycE : ∑ i ∈ Finset.range 5, rightMul Xm ^ i = 0 := by
  have h : eval₂ (AdjoinRoot.of (cyclotomic 5 ℚ)) (AdjoinRoot.root (cyclotomic 5 ℚ))
      (∑ i ∈ Finset.range 5, (X : ℚ[X]) ^ i) = 0 := by
    rw [← cyc_eq]
    exact AdjoinRoot.eval₂_root _
  simp only [eval₂_finsetSum, eval₂_X_pow] at h
  rw [← Φ_root]
  simp only [← map_pow, ← map_sum, h, map_zero]

private lemma center_eq (c : Quaternion ℚ) (hc : c ∈ Subring.center (Quaternion ℚ)) :
    c = algebraMap ℚ (Quaternion ℚ) c.re := by
  rw [Subring.mem_center_iff] at hc
  obtain ⟨g, g0, g1, g2, g3⟩ : ∃ g : Quaternion ℚ, g.re = 0 ∧ g.imI = 1 ∧ g.imJ = 0 ∧ g.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ g : Quaternion ℚ, g.re = 0 ∧ g.imI = 0 ∧ g.imJ = 1 ∧ g.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 := hc g
  have h2 := hc k
  simp [Quaternion.ext_iff, g0, g1, g2, g3, k0, k1, k2, k3] at h1 h2
  ext <;> simp <;> linarith

private lemma isCentral : OMA.S_mo_334834.IsCentralSubfield Φ.range := by
  refine ⟨fun c hc => ?_, fun h => ?_, ?_, ?_⟩
  · refine ⟨Φ (AdjoinRoot.mk _ (C c.re)), ⟨_, rfl⟩, fun v => ?_⟩
    rw [Φ_mk, aeval_C, rightMul_apply]
    funext j
    rw [Matrix.algebraMap_eq_diagonal, Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [show (algebraMap ℚ (Fin 2 → H) c.re) j = algebraMap ℚ H c.re from rfl]
    calc v j * algebraMap ℚ H c.re = algebraMap ℚ H c.re * v j := (Algebra.commutes _ _).symm
      _ = c * v j := by rw [← center_eq c hc]
  · have := congrArg (fun f : Module.End H V => f (fun _ => 1) 0) h
    simp at this
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩ hx
    refine ⟨Φ x⁻¹, ⟨_, rfl⟩, ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (map_zero Φ)
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]

private lemma pow_apply_basis {n : ℕ} (b : Module.Basis (Fin n) H V) (f : Module.End H V)
    (M : Matrix (Fin n) (Fin n) H) (hf : ∀ i, f (b i) = ∑ j, M i j • b j) :
    ∀ m i, (f ^ m) (b i) = ∑ j, (M ^ m) i j • b j := by
  intro m
  induction m with
  | zero => intro i; simp [Matrix.one_apply]
  | succ m ih =>
    intro i
    rw [pow_succ, Module.End.mul_apply, hf, map_sum, pow_succ']
    simp_rw [map_smul, ih, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]

private lemma no_sqrt5 (h : Quaternion ℚ) (hh : h * h = 1 + 1 + 1 + 1 + 1) : False := by
  have e0 := congrArg QuaternionAlgebra.re hh
  have e1 := congrArg QuaternionAlgebra.imI hh
  have e2 := congrArg QuaternionAlgebra.imJ hh
  have e3 := congrArg QuaternionAlgebra.imK hh
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at e0 e1 e2 e3
  by_cases hr : h.re = 0
  · rw [hr] at e0
    nlinarith [sq_nonneg h.imI, sq_nonneg h.imJ, sq_nonneg h.imK]
  · have hI : h.imI = 0 :=
      (mul_eq_zero.mp (by linear_combination e1 / 2 : h.re * h.imI = 0)).resolve_left hr
    have hJ : h.imJ = 0 :=
      (mul_eq_zero.mp (by linear_combination e2 / 2 : h.re * h.imJ = 0)).resolve_left hr
    have hK : h.imK = 0 :=
      (mul_eq_zero.mp (by linear_combination e3 / 2 : h.re * h.imK = 0)).resolve_left hr
    rw [hI, hJ, hK] at e0
    have hq : ((h.re : ℝ)) ^ 2 = 5 := by exact_mod_cast (by linear_combination e0 : h.re ^ 2 = 5)
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
    apply hirr
    refine ⟨|h.re|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hq]

private lemma no_descent (L : Subfield H) (hcomm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a)
    (n : ℕ) (b : Module.Basis (Fin n) H V)
    (hb : ∀ e ∈ Φ.range, ∀ i : Fin n,
      ∃ c : Fin n → H, (∀ j, c j ∈ L) ∧ e (b i) = ∑ j, c j • b j) : False := by
  have hn : n = 2 := by
    have := Module.finrank_eq_card_basis b
    simpa [Module.finrank_fin_fun] using this.symm
  subst hn
  choose C hCL hC using hb (rightMul Xm) ⟨_, Φ_root⟩
  have hpow := pow_apply_basis b (rightMul Xm) (Matrix.of C) (by simpa using hC)
  have hzero : ∀ i, ∑ j, (∑ m ∈ Finset.range 5, (Matrix.of C) ^ m) i j • b j = 0 := by
    intro i
    have := congrArg (fun f : Module.End H V => f (b i)) cycE
    simp only [LinearMap.sum_apply, hpow, LinearMap.zero_apply] at this
    rw [← this]
    simp only [Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hP : ∀ i j, (∑ m ∈ Finset.range 5, (Matrix.of C) ^ m) i j = 0 := fun i =>
    Fintype.linearIndependent_iff.mp b.linearIndependent _ (hzero i)
  obtain ⟨D, hDmap⟩ : ∃ D : Matrix (Fin 2) (Fin 2) L, L.subtype.mapMatrix D = Matrix.of C :=
    ⟨fun i j => ⟨C i j, hCL i j⟩, Matrix.ext fun i j => rfl⟩
  have h2 : L.subtype.mapMatrix (∑ m ∈ Finset.range 5, D ^ m) =
      ∑ m ∈ Finset.range 5, (Matrix.of C) ^ m := by
    rw [map_sum]
    simp_rw [map_pow, hDmap]
  have hD : ∀ i j, (∑ m ∈ Finset.range 5, D ^ m) i j = 0 := by
    intro i j
    have := congrFun (congrFun h2 i) j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hP i j] at this
    exact Subtype.ext this
  have e00 := hD 0 0
  have e01 := hD 0 1
  have e10 := hD 1 0
  have e11 := hD 1 1
  simp [Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  clear hP hzero hpow hC h2 hDmap hD
  generalize D 0 0 = a at e00 e01 e10 e11
  generalize D 0 1 = p at e00 e01 e10 e11
  generalize D 1 0 = q at e00 e01 e10 e11
  generalize D 1 1 = e at e00 e01 e10 e11
  let _ : CommRing L :=
    { (inferInstance : Ring L) with mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  have hw : ∃ w : L, w * w = 1 + 1 + 1 + 1 + 1 := by
    have h01 : ((a + e) ^ 3 - 2 * (a + e) * (a * e - p * q) + (a + e) ^ 2 - (a * e - p * q) +
        (a + e) + 1) * p = 0 := by linear_combination e01
    have h10 : ((a + e) ^ 3 - 2 * (a + e) * (a * e - p * q) + (a + e) ^ 2 - (a * e - p * q) +
        (a + e) + 1) * q = 0 := by linear_combination e10
    by_cases hα : (a + e) ^ 3 - 2 * (a + e) * (a * e - p * q) + (a + e) ^ 2 - (a * e - p * q) +
        (a + e) + 1 = 0
    · have hβ : -(a + e) ^ 2 * (a * e - p * q) + (a * e - p * q) ^ 2 - (a + e) * (a * e - p * q) -
          (a * e - p * q) + 1 = 0 := by linear_combination e00 - a * hα
      by_cases hd1 : a * e - p * q = 1
      · exact ⟨2 * (a + e) + 1, by
          linear_combination (-4) * hβ - (4 * (a + e) ^ 2 + 4 * (a + e) - 4 * (a * e - p * q)) * hd1⟩
      · have hd5 : (a * e - p * q) ^ 5 = 1 := by
          linear_combination
            (-(a * e - p * q) ^ 3 * (a + e) - (a * e - p * q) ^ 2 * (a + e) - (a * e - p * q) ^ 2) * hα +
            ((a * e - p * q) ^ 3 - (a * e - p * q) ^ 2 * (a + e) ^ 2 + (a * e - p * q) ^ 2 -
              (a * e - p * q) * (a + e) ^ 2 - (a * e - p * q) * (a + e) - (a * e - p * q) - 1) * hβ
        have hphi : (a * e - p * q) ^ 4 + (a * e - p * q) ^ 3 + (a * e - p * q) ^ 2 +
            (a * e - p * q) + 1 = 0 := by
          have h' : ((a * e - p * q) - 1) * ((a * e - p * q) ^ 4 + (a * e - p * q) ^ 3 +
              (a * e - p * q) ^ 2 + (a * e - p * q) + 1) = 0 := by linear_combination hd5
          exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hd1)
        exact ⟨1 + 2 * (a * e - p * q) ^ 2 + 2 * (a * e - p * q) ^ 3, by
          linear_combination (4 * (a * e - p * q) ^ 2 + 4 * (a * e - p * q) - 4) * hphi⟩
    · have hp0 : p = 0 := (mul_eq_zero.mp h01).resolve_left hα
      have hq0 : q = 0 := (mul_eq_zero.mp h10).resolve_left hα
      subst hp0 hq0
      have hphi : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 := by linear_combination e00
      exact ⟨1 + 2 * a ^ 2 + 2 * a ^ 3, by linear_combination (4 * a ^ 2 + 4 * a - 4) * hphi⟩
  obtain ⟨w, hw⟩ := hw
  apply no_sqrt5 (w : H)
  have := congrArg (fun x : L => (x : H)) hw
  exact this

end OMA.P_mo_334834

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334834.main) := by
  intro hmain
  obtain ⟨L, ⟨-, hcomm⟩, n, b, hb⟩ :=
    hmain OMA.P_mo_334834.H OMA.P_mo_334834.V OMA.P_mo_334834.Φ.range OMA.P_mo_334834.isCentral
  exact OMA.P_mo_334834.no_descent L hcomm n b hb
