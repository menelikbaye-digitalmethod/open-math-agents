import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H2
-- (analytic rank 0 implies Mordell-Weil rank 0 over Q).
-- Credit: @ancientastronauttheorist
--
-- The Selmer route (Kato, Kolyvagin), with the Kummer embedding PROVED here.
-- H1: if L(E, s) does not vanish at s = 1 then the 2-power Selmer groups of E over Q have
--     bounded order: there is B such that for every n, any family of pairwise inequivalent
--     Selmer cocycles of level 2^n has at most B members. A Selmer cocycle of level 2^n is a
--     continuous crossed homomorphism from Gal(Qbar/Q) to E(Qbar) with values killed by 2^n
--     which is a coboundary in E over the algebraic closure of every completion of Q; two are
--     equivalent when they differ by the coboundary of a point killed by 2^n.
--     (Kolyvagin 1990 with Gross-Zagier 1986 and Bump-Friedberg-Hoffstein 1990; Kato 2004.)
-- H2: the Mordell-Weil theorem over Q, word for word the step
--     WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.
-- What main proves: the Kummer embedding of E(Q)/2^n E(Q) into the Selmer classes of level 2^n
-- (division of points over Qbar by powers of 2, continuity, the cocycle identity, local
-- triviality at every place, and Galois descent of points for injectivity), and the fact that
-- a finitely generated abelian group whose quotients by 2^n are uniformly bounded has rank 0.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain

open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∃ B : ℕ, ∀ (n : ℕ)
      (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
      (∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
        (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
        (∀ σ, 2 ^ n • c σ = 0) ∧
        (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
            ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.map (W' := E) j (c σ) =
                  Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (v : HeightOneSpectrum (𝓞 ℚ))
            (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
          ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
            ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
              (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.map (W' := E) j (c σ) =
                  Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P)) →
      (∀ c ∈ S, ∀ d ∈ S,
        (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
          ∀ σ, c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → c = d) →
      S.card ≤ B

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

-- DIV. Over the algebraic closure every point is divisible by every power of 2.
theorem div2_four_ne_zero {Ω : Type*} [Field Ω] (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem div2_equation_iff {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (div2_four_ne_zero h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem div2_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

theorem div2_exists_half {Ω : Type*} [Field Ω] {W : Affine Ω} [W.IsElliptic] {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃)
      ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃) + W.a₃) / 2),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  have heqiff := div2_equation_iff hb2 hb4 hb6 h2
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := div2_four_ne_zero h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃ with hxQ
  have hYQ : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 =
      (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [hα, hβ]
    field_simp
    ring
  set yQ := (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [heqiff, hYQ, hα, hβ, hxQ]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ]
    ring

theorem div2_exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem div2_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    (h2 : (2 : Ω) ≠ 0) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := div2_exists_vieta (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)
  have h4 := div2_four_ne_zero h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination h₁
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (div2_equation_iff hb2 hb4 hb6 h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ :=
        div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

-- DIV. Over the algebraic closure every point is divisible by every power of 2.
theorem div_two_pow (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (X : Affine.Point (E⁄(AlgebraicClosure ℚ))) (n : ℕ) :
    ∃ Q : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • Q = X := by
  have h2 : (2 : AlgebraicClosure ℚ) ≠ 0 := two_ne_zero
  have hE : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  induction n generalizing X with
  | zero => exact ⟨X, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih X
    obtain ⟨Q, hQ⟩ := div2_two_nsmul_eq h2 Y
    exact ⟨Q, by rw [pow_succ, mul_smul, hQ, hY]⟩

-- IOTA. Base change of rational points to the algebraic closure: an injective homomorphism
-- whose image is exactly the set of points fixed by the absolute Galois group.
-- IOTA helper. Galois descent of points along a Galois extension K of ℚ.
theorem iota_descent (E : WeierstrassCurve.Affine ℚ) (K : Type) [Field K] [Algebra ℚ K]
    [DecidableEq K] [IsGalois ℚ K] :
    ∃ ι : E.Point →+ Affine.Point (E⁄K),
      Function.Injective ι ∧
      (∀ (σ : K ≃ₐ[ℚ] K) (P : E.Point), Affine.Point.map (W' := E) σ.toAlgHom (ι P) = ι P) ∧
      (∀ X : Affine.Point (E⁄K),
        (∀ σ : K ≃ₐ[ℚ] K, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  refine ⟨Affine.Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K),
    Affine.Point.map_injective _, fun σ P => ?_, fun X hX => ?_⟩
  · refine (Affine.Point.map_map (W' := E) (f := Algebra.ofId ℚ K) (g := σ.toAlgHom)
      (P : (E⁄ℚ).Point)).trans ?_
    rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId ℚ K)) (Algebra.ofId ℚ K)]
    rfl
  · rcases X with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hxy : ∀ σ : K ≃ₐ[ℚ] K, σ x = x ∧ σ y = y := fun σ => by
        have hσ := hX σ
        rw [Affine.Point.map_some, Affine.Point.some.injEq] at hσ
        exact hσ
      obtain ⟨a, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
      obtain ⟨b, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
      have h' : (E⁄ℚ).Nonsingular a b :=
        (E.baseChange_nonsingular (Algebra.ofId ℚ K).injective a b).mp h
      exact ⟨Affine.Point.some a b h', rfl⟩

-- IOTA. Base change of rational points to the algebraic closure: an injective homomorphism
-- whose image is exactly the set of points fixed by the absolute Galois group.
theorem exists_iota (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ ι : E.Point →+ Affine.Point (E⁄(AlgebraicClosure ℚ)),
      Function.Injective ι ∧
      (∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E.Point),
        Affine.Point.map (W' := E) σ.toAlgHom (ι P) = ι P) ∧
      (∀ X : Affine.Point (E⁄(AlgebraicClosure ℚ)),
        (∀ σ : Field.absoluteGaloisGroup ℚ, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  have : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  exact iota_descent E (AlgebraicClosure ℚ)

-- OPEN. The coboundary of a geometric point is continuous for the discrete topology.
theorem ocl_coordinate_locallyConstant {K : Type*} [Field K] (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

theorem ocl_orbit_locallyConstant {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
    (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) σ.toAlgHom Q) := by
  cases Q with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(ocl_coordinate_locallyConstant x).eventually_eq σ,
      (ocl_coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

-- OPEN. The coboundary of a geometric point is continuous for the discrete topology.
theorem coboundary_isOpen (E : WeierstrassCurve.Affine ℚ)
    (Q P : Affine.Point (E⁄(AlgebraicClosure ℚ))) :
    IsOpen {σ : Field.absoluteGaloisGroup ℚ |
      Affine.Point.map (W' := E) σ.toAlgHom Q - Q = P} :=
  ((ocl_orbit_locallyConstant E Q).comp (fun R : Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ R - Q)).isOpen_fiber P

-- COC. The coboundary of a geometric point is a crossed homomorphism.
theorem coboundary_mul (E : WeierstrassCurve.Affine ℚ)
    (Q : Affine.Point (E⁄(AlgebraicClosure ℚ))) (σ τ : Field.absoluteGaloisGroup ℚ) :
    Affine.Point.map (W' := E) (σ * τ).toAlgHom Q - Q =
      (Affine.Point.map (W' := E) σ.toAlgHom Q - Q) +
        Affine.Point.map (W' := E) σ.toAlgHom
          (Affine.Point.map (W' := E) τ.toAlgHom Q - Q) := by
  simp only [map_sub, Affine.Point.map_map]
  change Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q = _
  abel

-- LOC. A global coboundary is a coboundary over the algebraic closure of any extension.
theorem coboundary_local (E : WeierstrassCurve.Affine ℚ) (V : Type) [Field V] [Algebra ℚ V]
    (Q : Affine.Point (E⁄(AlgebraicClosure ℚ)))
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V) :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup ℚ),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom Q - Q) =
            Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P := by
  refine ⟨Affine.Point.map (W' := E) j Q, fun τ σ h ↦ ?_⟩
  simp only [map_sub]
  congr 1
  cases Q with
  | zero => rfl
  | some x y hxy =>
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨(h x).symm, (h y).symm⟩

-- KUM. The Kummer embedding: under H1, pairwise incongruent rational points modulo 2^n
-- give pairwise inequivalent Selmer cocycles, so their number is bounded.
theorem kummer_bound (h1 : H1) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1 = 0) :
    ∃ B : ℕ, ∀ (n : ℕ) (F : Finset E.Point),
      (∀ x ∈ F, ∀ y ∈ F, (∃ z : E.Point, x - y = 2 ^ n • z) → x = y) → F.card ≤ B := by
  obtain ⟨B, hB⟩ := h1 E L hL h0
  refine ⟨B, fun n F hF => ?_⟩
  obtain ⟨ι, hinj, hfix, hdesc⟩ := exists_iota E
  choose q hq using fun P : E.Point => div_two_pow E (ι P) n
  let κ : E.Point → Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)) :=
    fun P σ => Affine.Point.map (W' := E) σ.toAlgHom (q P) - q P
  have key : ∀ P ∈ F, ∀ P' ∈ F, ∀ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 →
      (∀ σ, κ P σ - κ P' σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → P = P' := by
    intro P hP P' hP' T hT hσ
    have hX : ∀ σ : Field.absoluteGaloisGroup ℚ,
        Affine.Point.map (W' := E) σ.toAlgHom (q P - q P' - T) = q P - q P' - T := by
      intro σ
      have h := hσ σ
      simp only [κ] at h
      rw [map_sub, map_sub]
      calc Affine.Point.map (W' := E) σ.toAlgHom (q P) - Affine.Point.map (W' := E) σ.toAlgHom (q P')
              - Affine.Point.map (W' := E) σ.toAlgHom T
            = ((Affine.Point.map (W' := E) σ.toAlgHom (q P) - q P)
                - (Affine.Point.map (W' := E) σ.toAlgHom (q P') - q P')
                - (Affine.Point.map (W' := E) σ.toAlgHom T - T)) + (q P - q P' - T) := by abel
        _ = q P - q P' - T := by rw [h, sub_self, zero_add]
    obtain ⟨R, hR⟩ := hdesc _ hX
    have hι : ι (P - P') = ι (2 ^ n • R) := by
      calc ι (P - P') = 2 ^ n • q P - 2 ^ n • q P' := by rw [map_sub, hq, hq]
        _ = 2 ^ n • (q P - q P' - T) := by rw [nsmul_sub, nsmul_sub, hT, sub_zero]
        _ = 2 ^ n • ι R := by rw [hR]
        _ = ι (2 ^ n • R) := (map_nsmul ι _ _).symm
    exact hF P hP P' hP' ⟨R, hinj hι⟩
  have hinjOn : Set.InjOn κ F := by
    intro P hP P' hP' h
    refine key P hP P' hP' 0 (nsmul_zero _) (fun σ => ?_)
    rw [h, sub_self, map_zero, sub_zero]
  rw [← Finset.card_image_of_injOn hinjOn]
  refine hB n (F.image κ) ?_ ?_
  · intro c hc
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨fun Pt => coboundary_isOpen E (q P) Pt, fun σ τ => coboundary_mul E (q P) σ τ,
      fun σ => ?_, fun v j => coboundary_local E v.Completion (q P) j,
      fun v j => coboundary_local E (v.adicCompletion ℚ) (q P) j⟩
    show 2 ^ n • (Affine.Point.map (W' := E) σ.toAlgHom (q P) - q P) = 0
    rw [nsmul_sub, ← map_nsmul, hq, hfix, sub_self]
  · intro c hc d hd hcd
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨T, hT, hσ⟩ := hcd
    rw [key P hP P' hP' T hT hσ]

-- ALG. A finitely generated abelian group in which families of elements pairwise incongruent
-- modulo 2^n have bounded size has rank 0.
-- ALG. A finitely generated abelian group in which families of elements pairwise incongruent
-- modulo 2^n have bounded size has rank 0.
theorem finrank_eq_zero_of_bounded {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (B : ℕ)
    (h : ∀ (n : ℕ) (F : Finset A),
      (∀ x ∈ F, ∀ y ∈ F, (∃ z : A, x - y = 2 ^ n • z) → x = y) → F.card ≤ B) :
    Module.finrank ℤ A = 0 := by
  by_contra hne
  have hpos : 0 < Module.finrank ℤ A := Nat.pos_of_ne_zero hne
  have hM : Module.finrank ℤ (A ⧸ Submodule.torsion ℤ A) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have : Module.Free ℤ (A ⧸ Submodule.torsion ℤ A) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (A ⧸ Submodule.torsion ℤ A)
  have hne' : Nonempty (Module.Free.ChooseBasisIndex ℤ (A ⧸ Submodule.torsion ℤ A)) := by
    rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_chooseBasisIndex]
    omega
  obtain ⟨i⟩ := hne'
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (Submodule.torsion ℤ A) (b i)
  let φ : A →ₗ[ℤ] ℤ := (b.coord i).comp (Submodule.mkQ (Submodule.torsion ℤ A))
  have hφa : φ a = 1 := by
    simp [φ, ha]
  have hφk : ∀ k : ℕ, φ (k • a) = (k : ℤ) := by
    intro k
    rw [map_nsmul, hφa]
    simp
  have hB : (B : ℤ) < 2 ^ B := by exact_mod_cast Nat.lt_two_pow_self
  have hinj : Function.Injective (fun k : ℕ => k • a) := by
    intro k k' hkk
    have := congrArg φ hkk
    simp only [hφk] at this
    exact_mod_cast this
  have key := h B ((Finset.range (B + 1)).image (fun k : ℕ => k • a)) (by
    intro x hx y hy hxy
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hy
    have hk1 := Finset.mem_range.mp hk
    have hk2 := Finset.mem_range.mp hk'
    have h2 := congrArg φ hz
    rw [map_sub, hφk, hφk, map_nsmul] at h2
    have h3 : (k : ℤ) - k' = 2 ^ B * φ z := by
      rw [h2]
      simp
    have hz0 : φ z = 0 := by
      by_contra hw
      have hk1' : (k : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp hk1
      have hk2' : (k' : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp hk2
      have hpow : (0 : ℤ) < 2 ^ B := by positivity
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · nlinarith
      · nlinarith
    rw [hz0, mul_zero, sub_eq_zero] at h3
    have : k = k' := by exact_mod_cast h3
    rw [this])
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at key
  omega

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2 := by
  intro h1 h2 E hE L hL h0
  obtain ⟨B, hB⟩ := kummer_bound h1 E L hL h0
  haveI : Module.Finite ℤ E.Point := h2 E
  exact finrank_eq_zero_of_bounded B hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3
