import OMAStatements.S_wp_grothendieck_katz_p_curvature_conjecture

/-!
Reduction of the Grothendieck-Katz p-curvature conjecture for linear ordinary differential
systems over rational function fields of number fields into the rank-1 scalar case (n = 1,
proved by Honda and Katz in 1972) and the higher-rank case (2 <= n).

Unconditional results established before splitting:
1. Universal quotient-rule representation rationalDerivative_div_algebraMap on RatFunc F for
   arbitrary polynomial numerators and nonzero denominators, independent of reduced num/denom
   representatives.
2. Complete proof that rationalDerivative is a genuine F-linear derivation
   Derivation F (RatFunc F) (RatFunc F) satisfying additivity, scalar linearity, vanishing on
   constants, and the Leibniz product rule.
3. Exact characterization systemMatrix_eq_zero_iff proving systemMatrix (algebraMap (O_K) K)
   num den = 0 iff num = 0 when den != 0, and unconditional construction of the identity
   fundamental solution matrix Y = 1 over L = RatFunc K resolving all zero-matrix systems
   (num = 0) across every rank n >= 1.
-/

open Filter NumberField IsDedekindDomain
open OMA.S_wp_grothendieck_katz_p_curvature_conjecture
open scoped BigOperators Polynomial

namespace OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1

private lemma rationalDerivative_div_algebraMap {F : Type} [Field F]
    (p q : F[X]) (hq : q ≠ 0) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  change rationalDerivative f = _
  have hden0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hdiv_eq : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    RatFunc.num_div_denom f
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp hdiv_eq
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congr_arg Polynomial.derivative hpoly
    simpa [Polynomial.derivative_mul] using hd
  have hcross : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    have hsub1 : (f.num.derivative * q + f.num * q.derivative) -
        (p.derivative * f.denom + p * f.denom.derivative) = 0 := sub_eq_zero.mpr hderiv
    have hsub2 : f.num * q - p * f.denom = 0 := sub_eq_zero.mpr hpoly
    calc (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2
        = (p.derivative * q - p * q.derivative) * f.denom ^ 2 +
            (f.denom * q) * ((f.num.derivative * q + f.num * q.derivative) -
              (p.derivative * f.denom + p * f.denom.derivative)) -
            (f.denom.derivative * q + q.derivative * f.denom) * (f.num * q - p * f.denom) := by
          ring
      _ = (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
          rw [hsub1, hsub2, mul_zero, mul_zero, add_zero, sub_zero]
  unfold rationalDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hden0) (pow_ne_zero 2 hq0)]
  have hmap := congr_arg (algebraMap F[X] (RatFunc F)) hcross
  simpa [map_mul, map_pow] using hmap

private lemma rationalDerivative_algebraMap_poly {F : Type} [Field F] (p : F[X]) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) p.derivative := by
  have hp_div : algebraMap F[X] (RatFunc F) p =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) 1 := by
    simp
  rw [hp_div, rationalDerivative_div_algebraMap p 1 one_ne_zero]
  simp

private lemma rationalDerivative_const {F : Type} [Field F] (c : F) :
    rationalDerivative (algebraMap F (RatFunc F) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c, Polynomial.algebraMap_eq,
    rationalDerivative_algebraMap_poly]
  simp

private lemma rationalDerivative_one {F : Type} [Field F] :
    rationalDerivative (1 : RatFunc F) = 0 := by
  simpa using rationalDerivative_const (1 : F)

private lemma rationalDerivative_add {F : Type} [Field F] (f g : RatFunc F) :
    rationalDerivative (f + g) = rationalDerivative f + rationalDerivative g := by
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd_ne : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd_ne
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd_ne
  have hsum_eq : f + g =
      algebraMap F[X] (RatFunc F) (f.num * g.denom + f.denom * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hfd0 hgd0, ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [hsum_eq, rationalDerivative_div_algebraMap _ _ (mul_ne_zero hfd_ne hgd_ne)]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

private lemma rationalDerivative_mul {F : Type} [Field F] (f g : RatFunc F) :
    rationalDerivative (f * g) = f * rationalDerivative g + g * rationalDerivative f := by
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd_ne : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd_ne
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd_ne
  have hprod_eq : f * g =
      algebraMap F[X] (RatFunc F) (f.num * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hrhs : f * rationalDerivative g + g * rationalDerivative f =
      (algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom) *
        rationalDerivative g +
      (algebraMap F[X] (RatFunc F) g.num / algebraMap F[X] (RatFunc F) g.denom) *
        rationalDerivative f := by
    rw [RatFunc.num_div_denom f, RatFunc.num_div_denom g]
  rw [hprod_eq, rationalDerivative_div_algebraMap _ _ (mul_ne_zero hfd_ne hgd_ne), hrhs]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

private lemma rationalDerivative_smul {F : Type} [Field F] (c : F) (f : RatFunc F) :
    rationalDerivative (c • f) = c • rationalDerivative f := by
  rw [Algebra.smul_def, Algebra.smul_def, rationalDerivative_mul,
    rationalDerivative_const, mul_zero, add_zero]

private lemma exists_rationalDerivation (K : Type) [Field K] :
    ∃ D₀ : Derivation K (RatFunc K) (RatFunc K),
      ∀ f : RatFunc K, D₀ f = rationalDerivative f := by
  refine ⟨{ toFun := rationalDerivative
            map_add' := rationalDerivative_add
            map_smul' := rationalDerivative_smul
            map_one_eq_zero' := rationalDerivative_one
            leibniz' := fun a b => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
              exact rationalDerivative_mul a b },
    fun _ => rfl⟩

private lemma algebraicSolutions_zero {K : Type} [Field K] {n : ℕ} :
    algebraicSolutions (0 : Matrix (Fin n) (Fin n) (RatFunc K)) := by
  obtain ⟨D₀, hD₀⟩ := exists_rationalDerivation K
  refine ⟨RatFunc K, inferInstance, inferInstance, Algebra.id (RatFunc K),
    IsScalarTower.right, Module.Finite.self (RatFunc K), D₀,
    fun f => by simpa using hD₀ f,
    (1 : Matrix (Fin n) (Fin n) (RatFunc K)), by simp, fun i j => ?_⟩
  simp only [Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  by_cases hij : i = j
  · subst hij
    simp [hD₀, rationalDerivative_one]
  · simp [Matrix.one_apply_ne hij]

private lemma systemMatrix_eq_zero_iff {K : Type} [Field K] [NumberField K] {n : ℕ}
    (num : Matrix (Fin n) (Fin n) (Polynomial (𝓞 K))) {den : Polynomial (𝓞 K)}
    (hden : den ≠ 0) :
    systemMatrix (algebraMap (𝓞 K) K) num den = 0 ↔ num = 0 := by
  have hinj : Function.Injective (algebraMap (𝓞 K) K) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hden_map : den.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hden
  have hden_rf : algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden_map
  constructor
  · intro hsys
    ext i j : 1
    simp only [Matrix.zero_apply]
    have hij := congr_fun (congr_fun hsys i) j
    unfold systemMatrix at hij
    simp only [Matrix.zero_apply, div_eq_zero_iff, hden_rf, or_false] at hij
    have hmap0 : (num i j).map (algebraMap (𝓞 K) K) = 0 :=
      (RatFunc.algebraMap_injective K) (by simpa using hij)
    have hzero : (0 : Polynomial (𝓞 K)).map (algebraMap (𝓞 K) K) = 0 := by simp
    exact Polynomial.map_injective _ hinj (hmap0.trans hzero.symm)
  · rintro rfl
    ext i j
    unfold systemMatrix
    simp

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K)),
    (∀ f : RatFunc K, D₀ f = rationalDerivative f) →
    ∀ (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K)),
      num ≠ 0 → den ≠ 0 →
      systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0 →
      (∀ᶠ v in cofinite, goodAt num den v) →
      algebraicSolutions (systemMatrix (algebraMap (𝓞 K) K) num den)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K)),
    (∀ f : RatFunc K, D₀ f = rationalDerivative f) →
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (num : Matrix (Fin n) (Fin n) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K)),
        num ≠ 0 → den ≠ 0 →
        systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0 →
        (∀ᶠ v in cofinite, goodAt num den v) →
        algebraicSolutions (systemMatrix (algebraMap (𝓞 K) K) num den)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_grothendieck_katz_p_curvature_conjecture.main := by
  intro h1 h2 K _ _ n num den hn hden hgood
  by_cases hnum : num = 0
  · rw [(systemMatrix_eq_zero_iff num hden).mpr hnum]
    exact algebraicSolutions_zero
  · have hsys : systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0 :=
      fun h0 => hnum ((systemMatrix_eq_zero_iff num hden).mp h0)
    obtain ⟨D₀, hD₀⟩ := exists_rationalDerivation K
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 K D₀ hD₀ num den hnum hden hsys hgood
    · have hn2 : 2 ≤ n := by omega
      exact h2 K D₀ hD₀ n hn2 num den hnum hden hsys hgood

end OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1
