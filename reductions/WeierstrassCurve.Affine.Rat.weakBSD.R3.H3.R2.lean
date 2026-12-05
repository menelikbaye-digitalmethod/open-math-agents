import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3
-- (analytic rank 1 implies Mordell-Weil rank 1).
-- Credit: @ancientastronauttheorist
--
-- Notation: for d : ℤ, E^d is the quadratic twist y² = x³ + d(b₂/4)x² + d²(b₄/2)x + d³(b₆/4).
-- Heegner condition on d (no conductor needed): every prime p dividing
--     2 · num(Δ) · den(a₁) ⋯ den(a₆) is prime to d and d is a square mod p³, i.e. p splits in ℚ(√d).
-- H1 (Gross-Zagier 1986, with Waldspurger / Bump-Friedberg-Hoffstein for the auxiliary field):
--     analytic rank 1 gives a rational point of infinite order.
-- H2 (Waldspurger 1985, Bump-Friedberg-Hoffstein 1990, Murty-Murty 1991, Friedberg-Hoffstein 1995
--     with prescribed local conditions): if ord_{s=1} L(E,s) = 1 there is a Heegner d < 0 with
--     ord_{s=1} L(E^d,s) = 0.
-- H3 (Gross-Zagier + Kolyvagin 1988-90 over K = ℚ(√d), under the Heegner hypothesis): if
--     ord L(E) = 1 and ord L(E^d) = 0, so ord L(E/K) = 1, then E(K) has ℤ-rank at most 1.
-- main: constructs K = ℚ[X]/(X² - d) and the injective base-change homomorphism E(ℚ) → E(K), so
--     1 ≤ rank E(ℚ) ≤ rank E(K) ≤ 1.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2

open WeierstrassCurve WeierstrassCurve.Affine

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      meromorphicOrderAt L₁ 1 = 0

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L₁ 1 = 0 →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      Module.rank ℤ (E⁄K).Point ≤ 1

/-- For `d < 0` the ring `ℚ[X]/(X² - d)` is a quadratic number field with a square root `r` of `d`
and an automorphism sending `r` to `-r`. (Same statement as in the sibling reduction R3.H2.R1.) -/
theorem exists_quadratic_field (d : ℤ) (hd : d < 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      ∃ (r : K) (σ : K →ₐ[ℚ] K), r ^ 2 = (d : K) ∧ σ r = -r := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; simp
    · intro x hx
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hx
      nlinarith [sq_nonneg x]
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
  have hroot : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
      ((d : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h
    rw [sub_eq_zero] at h
    exact h.trans (map_intCast _ _)
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)), inferInstance, inferInstance,
    ?_, AdjoinRoot.root _,
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (-AdjoinRoot.root _) ?_, hroot, ?_⟩
  · rw [PowerBasis.finrank (AdjoinRoot.powerBasis hirr.ne_zero), AdjoinRoot.powerBasis_dim, hdeg]
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      neg_sq, hroot]
    exact sub_eq_zero.2 (map_intCast _ _).symm
  · exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Base change `E(ℚ) → E(K)` is an injective homomorphism. -/
theorem exists_baseChange_hom (E : WeierstrassCurve.Affine ℚ) {K : Type} [Field K] [CharZero K]
    [DecidableEq K] :
    ∃ φ : E.Point →+ (E⁄K).Point, Function.Injective φ := by
  exact ⟨Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K), Point.map_injective _⟩

/-- An injective homomorphism does not decrease the `ℤ`-rank. -/
theorem rank_le_of_injective_addMonoidHom {A M : Type} [AddCommGroup A] [AddCommGroup M]
    (φ : A →+ M) (hφ : Function.Injective φ) : Module.rank ℤ A ≤ Module.rank ℤ M :=
  LinearMap.rank_le_of_injective φ.toIntLinearMap hφ

/-- A group of `ℤ`-rank at most one with an element of infinite order has `finrank` one. -/
theorem finrank_eq_one_of_rank_le_one {A : Type} [AddCommGroup A] (h : Module.rank ℤ A ≤ 1)
    (a : A) (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) : Module.finrank ℤ A = 1 := by
  have h0 : Module.rank ℤ A ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hma⟩ := rank_eq_zero_iff.mp h0 a
    apply ha m.natAbs (by simpa using hm)
    rcases Int.natAbs_eq m with e | e
    · rw [← natCast_zsmul, ← e]; exact hma
    · have e' : (m.natAbs : ℤ) = -m := by omega
      rw [← natCast_zsmul, e', neg_smul, hma, neg_zero]
  apply Module.finrank_eq_of_rank_eq
  rw [Nat.cast_one]
  exact le_antisymm h (Cardinal.one_le_iff_ne_zero.mpr h0)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3 := by
  intro h1 h2 h3 E hE L hL hord
  obtain ⟨P, hP⟩ := h1 E L hL hord
  obtain ⟨d, hd, hheeg, L₁, hL₁, h0⟩ := h2 E L hL hord
  obtain ⟨K, _, _, hK, r, σ, hr, hσ⟩ := exists_quadratic_field d hd
  classical
  have hrank := h3 E d L L₁ hd hheeg hL hord hL₁ h0 K hK ⟨r, hr⟩
  obtain ⟨φ, hφ⟩ := exists_baseChange_hom E (K := K)
  exact finrank_eq_one_of_rank_le_one ((rank_le_of_injective_addMonoidHom φ hφ).trans hrank) P hP

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
