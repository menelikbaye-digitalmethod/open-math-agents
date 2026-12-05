import OMAStatements.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
import Mathlib.Algebra.Field.TransferInstance

/-!
# Reduction of Hilbert's Tenth Problem over Number Fields (Denef–Lipshitz / MRDP Decomposition)

Reduces the undecidability of Hilbert's tenth problem over the ring of integers `𝓞 K` of every
number field `K : Type u` (in any integral basis) to two classical components:

1. Universe descent to `Type 0`: since any number field `K : Type u` is finite-dimensional over
   `ℚ`, it is `Small.{0}`, so we construct an isomorphic copy `K₀ : Type` with transferred
   `Field`, `NumberField`, and integral basis `basis₀` preserving `HasIntegralSolution`.
2. Many-one computable reduction from `H1` (Matiyasevich's theorem / MRDP over `ℤ`) via `H2`
   (effective Diophantine reduction from `ℤ` to `𝓞 K` for every `K : Type`).
-/

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

private lemma computablePred_of_many_one {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} {φ : α → β}
    (hφ : Computable φ) (hq : ComputablePred q) (hiff : ∀ a, p a ↔ q (φ a)) :
    ComputablePred p := by
  rw [ComputablePred.computable_iff] at hq ⊢
  obtain ⟨f, hf, hqf⟩ := hq
  refine ⟨fun a => f (φ a), hf.comp hφ, ?_⟩
  funext a
  rw [propext (hiff a), hqf]

private lemma hasIntegralSolution_of_ringEquiv {K₁ K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    {degree : ℕ} (e : 𝓞 K₁ ≃+* 𝓞 K₂)
    (basis₁ : Module.Basis (Fin degree) ℤ (𝓞 K₁))
    (input : PolynomialInput degree) :
    HasIntegralSolution (basis₁.map (e.toIntAlgEquiv.toLinearEquiv)) input ↔
      HasIntegralSolution basis₁ input := by
  unfold HasIntegralSolution
  constructor <;> rintro ⟨hlen, x, hx⟩
  · refine ⟨hlen, fun i => e.symm (x i), ?_⟩
    apply e.injective
    rw [map_zero, map_list_sum, List.map_map]
    rw [← hx]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_mul, map_prod, map_pow, RingEquiv.apply_symm_apply]
    congr 1
  · refine ⟨hlen, fun i => e (x i), ?_⟩
    have h0 : e ((input.2.map fun monomial =>
        basis₁.equivFun.symm monomial.2 *
          ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0).sum) = 0 := by
      rw [hx, map_zero]
    rw [map_list_sum, List.map_map] at h0
    rw [← h0]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_mul, map_prod, map_pow]
    congr 1

/-- Matiyasevich's theorem (MRDP): Hilbert's tenth problem over `ℤ` is undecidable. -/
def H1 : Prop :=
  ¬ ComputablePred (fun input : PolynomialInput 1 =>
    (∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
    ∃ x : Fin input.1 → ℤ,
      (input.2.map (fun monomial =>
        monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0)

/-- Effective many-one Diophantine reduction from `ℤ` to `𝓞 K` for every number field `K : Type`
and integral basis `basis : Module.Basis (Fin degree) ℤ (𝓞 K)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ)
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
    ∃ φ : PolynomialInput 1 → PolynomialInput degree,
      Computable φ ∧
      ∀ input : PolynomialInput 1,
        ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
          ∃ x : Fin input.1 → ℤ,
            (input.2.map (fun monomial =>
              monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
        HasIntegralSolution basis (φ input)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold.main := by
  intro h1 h2 K _ _ degree basis hcomp
  have : Small.{0} K := small_of_surjective (Module.finBasis ℚ K).equivFun.symm.surjective
  let e : Shrink.{0} K ≃ K := (equivShrink K).symm
  let : Field (Shrink.{0} K) := e.field
  let eRing : Shrink.{0} K ≃+* K := e.ringEquiv
  have : CharZero (Shrink.{0} K) :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa [map_natCast] using congrArg eRing hab)⟩
  let eAlg : Shrink.{0} K ≃ₐ[ℚ] K :=
    { eRing with
      commutes' := fun q => by
        change eRing (algebraMap ℚ (Shrink.{0} K) q) = algebraMap ℚ K q
        exact map_ratCast eRing q }
  have : FiniteDimensional ℚ (Shrink.{0} K) :=
    eAlg.symm.toLinearEquiv.finiteDimensional
  have : NumberField (Shrink.{0} K) := NumberField.mk
  let eO : 𝓞 K ≃+* 𝓞 (Shrink.{0} K) :=
    NumberField.RingOfIntegers.mapRingEquiv eRing.symm
  let basis₀ : Module.Basis (Fin degree) ℤ (𝓞 (Shrink.{0} K)) :=
    basis.map eO.toIntAlgEquiv.toLinearEquiv
  obtain ⟨φ, hφ, hiff⟩ := h2 (Shrink.{0} K) degree basis₀
  have hcomp₀ : ComputablePred (HasIntegralSolution basis₀) :=
    hcomp.of_eq fun inp => (hasIntegralSolution_of_ringEquiv eO basis inp).symm
  exact h1 (computablePred_of_many_one hφ hcomp₀ hiff)

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1
