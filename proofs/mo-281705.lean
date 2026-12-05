import OMAStatements.S_mo_281705
import Mathlib

-- Disproof at p = 5, g = 30 (30 is not divisible by 4). The functional
-- phi = 4 c(X^9 Y^21) + 3 c(X^13 Y^17) + 2 c(X^17 Y^13) + c(X^21 Y^9), where c(m) reads the coefficient
-- of the monomial m, satisfies phi(P|γ) = phi(P) for every γ in SL_2(F_5) and every P of degree 30, so
-- it vanishes on the span of the P|γ - P, while phi(X^21 Y^9) = 1. Invariance is checked on the
-- unipotent matrices U(x) = (1 x; 0 1) and L(y) = (1 0; y 1) by the binomial theorem (binomial
-- coefficients reduced mod 5 by Lucas), and every element of SL_2(F_5) is U(x) L(c) U(z), or L(1) times
-- such a product when c = 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_281705
open OMA.S_mo_281705 MvPolynomial

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Weights of the invariant functional on `X^a Y^b`. -/
def cc (a b : ℕ) : ZMod 5 :=
  (if a = 9 ∧ b = 21 then 4 else 0) + (if a = 13 ∧ b = 17 then 3 else 0) +
    (if a = 17 ∧ b = 13 then 2 else 0) + (if a = 21 ∧ b = 9 then 1 else 0)

/-- The invariant functional. -/
noncomputable def φ : MvPolynomial (Fin 2) (ZMod 5) →ₗ[ZMod 5] ZMod 5 where
  toFun P := 4 * coeff (Finsupp.single 0 9 + Finsupp.single 1 21) P +
    3 * coeff (Finsupp.single 0 13 + Finsupp.single 1 17) P +
    2 * coeff (Finsupp.single 0 17 + Finsupp.single 1 13) P +
    coeff (Finsupp.single 0 21 + Finsupp.single 1 9) P
  map_add' P Q := by simp only [coeff_add]; ring
  map_smul' r P := by simp only [coeff_smul, smul_eq_mul, RingHom.id_apply]; ring

lemma sing_eq (a b c d : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = Finsupp.single 0 c + Finsupp.single 1 d) ↔
      (a = c ∧ b = d) := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma XX (a b : ℕ) : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) (ZMod 5)) =
    monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

lemma φ_mono (r : ZMod 5) (a b : ℕ) : φ (C r * X 0 ^ a * X 1 ^ b) = r * cc a b := by
  rw [mul_assoc, XX, C_mul_monomial, mul_one]
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, coeff_monomial, sing_eq, cc]
  split_ifs <;> ring

lemma φ_XX (a b : ℕ) : φ (X 0 ^ a * X 1 ^ b) = cc a b := by
  simpa using φ_mono 1 a b

/-- Binomial coefficients mod 5 by Lucas. -/
lemma lucas5 (n k : ℕ) : (Nat.choose n k : ZMod 5) =
    ((Nat.choose (n % 5) (k % 5) * Nat.choose (n / 5) (k / 5) : ℕ) : ZMod 5) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma numU : ∀ x : ZMod 5, ∀ a < 31,
    (∑ i ∈ Finset.range (30 - a + 1), (Nat.choose (30 - a) i : ZMod 5) * (-x) ^ (30 - a - i) *
      cc (a + (30 - a - i)) i) = cc a (30 - a) := by
  simp only [lucas5]
  decide +kernel

lemma numL : ∀ y : ZMod 5, ∀ a < 31,
    (∑ i ∈ Finset.range (a + 1), (Nat.choose a i : ZMod 5) * (-y) ^ (a - i) *
      cc i (a - i + (30 - a))) = cc a (30 - a) := by
  simp only [lucas5]
  decide +kernel

/-- `U(x) = (1 x; 0 1)`. -/
def U (x : ZMod 5) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- `L(y) = (1 0; y 1)`. -/
def L (y : ZMod 5) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨!![1, 0; y, 1], by simp [Matrix.det_fin_two_of]⟩

lemma act_U (x : ZMod 5) (a b : ℕ) :
    act (U x) (X 0 ^ a * X 1 ^ b) = X 0 ^ a * (X 1 + -(C x * X 0)) ^ b := by
  simp [act, U, sub_eq_add_neg]

lemma act_L (y : ZMod 5) (a b : ℕ) :
    act (L y) (X 0 ^ a * X 1 ^ b) = (X 0 + -(C y * X 1)) ^ a * X 1 ^ b := by
  simp [act, L, sub_eq_add_neg]

lemma φ_U (x : ZMod 5) (a b : ℕ) :
    φ (act (U x) (X 0 ^ a * X 1 ^ b)) =
      ∑ i ∈ Finset.range (b + 1), (Nat.choose b i : ZMod 5) * (-x) ^ (b - i) *
        cc (a + (b - i)) i := by
  rw [act_U, add_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (X 0 ^ a * (X 1 ^ i * (-(C x * X 0)) ^ (b - i) *
      (Nat.choose b i : MvPolynomial (Fin 2) (ZMod 5)))) =
      C ((Nat.choose b i : ZMod 5) * (-x) ^ (b - i)) * X 0 ^ (a + (b - i)) * X 1 ^ i := by
    simp only [map_mul, map_pow, map_neg, map_natCast]
    ring
  rw [h, φ_mono]

lemma φ_L (y : ZMod 5) (a b : ℕ) :
    φ (act (L y) (X 0 ^ a * X 1 ^ b)) =
      ∑ i ∈ Finset.range (a + 1), (Nat.choose a i : ZMod 5) * (-y) ^ (a - i) *
        cc i (a - i + b) := by
  rw [act_L, add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (X 0 ^ i * (-(C y * X 1)) ^ (a - i) *
      (Nat.choose a i : MvPolynomial (Fin 2) (ZMod 5)) * X 1 ^ b) =
      C ((Nat.choose a i : ZMod 5) * (-y) ^ (a - i)) * X 0 ^ i * X 1 ^ (a - i + b) := by
    simp only [map_mul, map_pow, map_neg, map_natCast]
    ring
  rw [h, φ_mono]

lemma act_act (γ δ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (P : MvPolynomial (Fin 2) (ZMod 5)) :
    act γ (act δ P) = act (δ * γ) P := by
  unfold act
  rw [bind₁_bind₁]
  congr 2
  funext i
  fin_cases i <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma act_homog (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) {R : MvPolynomial (Fin 2) (ZMod 5)}
    (hR : R ∈ homogeneousSubmodule (Fin 2) (ZMod 5) 30) :
    act γ R ∈ homogeneousSubmodule (Fin 2) (ZMod 5) 30 := by
  rw [mem_homogeneousSubmodule] at hR ⊢
  unfold act
  rw [← aeval_eq_bind₁]
  exact hR.aeval (n := 1) _ (fun i => by
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))

lemma act_sum {ι : Type*} (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) (ZMod 5)) : act γ (∑ i ∈ s, f i) = ∑ i ∈ s, act γ (f i) := by
  unfold act
  exact map_sum _ _ _

lemma act_smul (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (r : ZMod 5)
    (P : MvPolynomial (Fin 2) (ZMod 5)) : act γ (r • P) = r • act γ P := by
  unfold act
  exact map_smul _ r P

/-- `γ` fixes the functional on homogeneous polynomials of degree 30. -/
def Sinv (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) : Prop :=
  ∀ R ∈ homogeneousSubmodule (Fin 2) (ZMod 5) 30, φ (act γ R) = φ R

lemma fs_eq (m : Fin 2 →₀ ℕ) : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

lemma Sinv_of_mono (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
    (h : ∀ a b : ℕ, a + b = 30 → φ (act γ (X 0 ^ a * X 1 ^ b)) = φ (X 0 ^ a * X 1 ^ b)) :
    Sinv γ := by
  intro R hR
  rw [mem_homogeneousSubmodule] at hR
  rw [R.as_sum, act_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hdeg : m 0 + m 1 = 30 := by
    have h30 := hR (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h30
  have hmono : monomial m (coeff m R) = coeff m R • (X 0 ^ (m 0) * X 1 ^ (m 1)) := by
    rw [XX, smul_monomial, smul_eq_mul, mul_one, ← fs_eq m]
  rw [hmono, act_smul, map_smul, map_smul, h _ _ hdeg]

lemma Sinv_U (x : ZMod 5) : Sinv (U x) := by
  apply Sinv_of_mono
  intro a b hab
  obtain rfl : b = 30 - a := by omega
  rw [φ_U, φ_XX]
  exact numU x a (by omega)

lemma Sinv_L (y : ZMod 5) : Sinv (L y) := by
  apply Sinv_of_mono
  intro a b hab
  obtain rfl : b = 30 - a := by omega
  rw [φ_L, φ_XX]
  exact numL y a (by omega)

lemma Sinv_mul {γ δ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)} (hδ : Sinv δ) (hγ : Sinv γ) :
    Sinv (δ * γ) := by
  intro R hR
  rw [← act_act, hγ _ (act_homog δ hR), hδ R hR]

lemma ULU (x c z : ZMod 5) :
    ((U x * L c * U z : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      !![1 + x * c, (1 + x * c) * z + x; c, c * z + 1] := by
  show !![1, x; 0, 1] * !![1, 0; c, 1] * !![1, z; 0, 1] = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma decomp (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (hc : γ 1 0 ≠ 0) :
    γ = U ((γ 0 0 - 1) / γ 1 0) * L (γ 1 0) * U ((γ 1 1 - 1) / γ 1 0) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2
    rwa [Matrix.det_fin_two] at h
  apply Subtype.ext
  rw [ULU, Matrix.eta_fin_two (γ : Matrix (Fin 2) (Fin 2) (ZMod 5))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

lemma Sinv_of_c (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (hc : γ 1 0 ≠ 0) : Sinv γ := by
  rw [decomp γ hc]
  exact Sinv_mul (Sinv_mul (Sinv_U _) (Sinv_L _)) (Sinv_U _)

lemma L_mul : L 1 * L (-1) = 1 := by
  apply Subtype.ext
  show !![1, 0; 1, 1] * !![1, 0; -1, 1] = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  norm_num

lemma Sinv_all (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) : Sinv γ := by
  by_cases hc : γ 1 0 = 0
  · have ha : γ 0 0 ≠ 0 := by
      intro ha
      have h := γ.2
      rw [Matrix.det_fin_two] at h
      simp [ha, hc] at h
    have h2 : (L (-1) * γ) 1 0 ≠ 0 := by
      show ((!![1, 0; -1, 1] * (γ : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    have key := Sinv_mul (Sinv_L 1) (Sinv_of_c _ h2)
    rwa [← mul_assoc, L_mul, one_mul] at key
  · exact Sinv_of_c γ hc

theorem solution : ¬ (∀ p : ℕ, p.Prime → ∀ g : ℕ, ¬ (p - 1 ∣ g) →
    ∀ P ∈ homogeneousSubmodule (Fin 2) (ZMod p) g,
      P ∈ Submodule.span (ZMod p)
        {Q | ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (R : MvPolynomial (Fin 2) (ZMod p)),
          R ∈ homogeneousSubmodule (Fin 2) (ZMod p) g ∧ Q = act γ R - R}) := by
  intro h
  have hP : (X 0 ^ 21 * X 1 ^ 9 : MvPolynomial (Fin 2) (ZMod 5)) ∈
      homogeneousSubmodule (Fin 2) (ZMod 5) 30 :=
    (isHomogeneous_X_pow (0 : Fin 2) 21).mul (isHomogeneous_X_pow (1 : Fin 2) 9)
  have hmem := h 5 (by norm_num) 30 (by decide) _ hP
  have hle : Submodule.span (ZMod 5)
      {Q | ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (R : MvPolynomial (Fin 2) (ZMod 5)),
        R ∈ homogeneousSubmodule (Fin 2) (ZMod 5) 30 ∧ Q = act γ R - R} ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro Q ⟨γ, R, hR, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Sinv_all γ R hR, sub_self]
  have h0 := hle hmem
  rw [LinearMap.mem_ker, φ_XX] at h0
  exact absurd h0 (by decide)

end OMA.P_mo_281705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281705.main) := OMA.P_mo_281705.solution
