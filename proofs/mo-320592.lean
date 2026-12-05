import OMAStatements.S_mo_320592
import Mathlib

/-!
# Disproof of MathOverflow #320592

We disprove `OMA.S_mo_320592.main` using the elliptic curve `E : y^2 = x^3 - x` over `ℝ`
(which has complex multiplication by `ℤ[i]`) and the degree-5 endomorphism
`ψ = 1 + 2 • [i] : E(ℝ̄) →+ E(ℝ̄)`.

Its kernel `Φ = ψ.ker` is a finite subgroup of order 5 consisting of `0` and the four affine
points `(x, y)` with `(1 + 2i) x^2 = 1`, and `ψ : E_{ℝ̄} → E_{ℝ̄}` is an algebraic isogeny onto
`E` itself (which is defined over `ℝ`). However, complex conjugation `σ ∈ Gal(ℝ̄ / ℝ)` sends a
point `(x₀, y₀) ∈ Φ` with `(1 + 2i) x₀^2 = 1` to `(σ x₀, σ y₀)` with `(1 - 2i) (σ x₀)^2 = 1`,
which does not lie in `Φ`.
-/

namespace OMA_mo_320592

open Polynomial

private abbrev K : Type := AlgebraicClosure ℝ

private def E₀ : WeierstrassCurve ℝ := ⟨0, 0, 0, -1, 0⟩

private lemma E₀_Δ : E₀.Δ = 64 := by
  simp [E₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

private instance E₀_isElliptic : E₀.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E₀_Δ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private noncomputable abbrev E : WeierstrassCurve.Affine K := E₀.toAffine.baseChange K

private instance E_isElliptic : E.IsElliptic := by
  change (E₀.map (algebraMap ℝ K)).IsElliptic
  infer_instance

private lemma E_a₁ : E.a₁ = 0 := by simp [E, E₀, WeierstrassCurve.baseChange]
private lemma E_a₂ : E.a₂ = 0 := by simp [E, E₀, WeierstrassCurve.baseChange]
private lemma E_a₃ : E.a₃ = 0 := by simp [E, E₀, WeierstrassCurve.baseChange]
private lemma E_a₄ : E.a₄ = -1 := by simp [E, E₀, WeierstrassCurve.baseChange]
private lemma E_a₆ : E.a₆ = 0 := by simp [E, E₀, WeierstrassCurve.baseChange]

private lemma E_equation_iff {x y : K} : E.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff, E_a₁, E_a₂, E_a₃, E_a₄, E_a₆]
  constructor <;> intro h <;> linear_combination h

private lemma E_nonsingular_iff {x y : K} : E.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, E_equation_iff]

private lemma E_negY (x y : K) : E.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, E_a₁, E_a₃]
  ring

private lemma E_addX (x₁ x₂ ℓ : K) : E.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, E_a₁, E_a₂]
  ring

private lemma E_addY_eq (x₁ x₂ y₁ ℓ : K) :
    E.addY x₁ x₂ y₁ ℓ = -(ℓ * (E.addX x₁ x₂ ℓ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, E_negY, WeierstrassCurve.Affine.negAddY]

private lemma E_addY (x₁ x₂ y₁ ℓ : K) :
    E.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [E_addY_eq, E_addX]

private lemma E_slope_eq [DecidableEq K] {x y : K} (hy : y ≠ 0) :
    E.slope x x y y = (3 * x ^ 2 - 1) / (2 * y) := by
  have hne : y ≠ E.negY x y := by
    rw [E_negY]
    intro h
    have h2 : (2 : K) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, E_a₁, E_a₂, E_a₄, E_negY]
  ring_nf

private lemma E_slope_ne [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    E.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
  WeierstrassCurve.Affine.slope_of_X_ne hx

private theorem complexIsAlgClosure : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

private noncomputable def eK : K ≃ₐ[ℝ] ℂ :=
  let : IsAlgClosure ℝ ℂ := complexIsAlgClosure
  IsAlgClosure.equiv ℝ K ℂ

private noncomputable def iK : K := eK.symm Complex.I

private lemma iK_sq : iK ^ 2 = -1 := by
  have h : eK (iK ^ 2) = eK (-1) := by
    simp [iK, Complex.I_sq]
  exact eK.injective h

private lemma iK_pow3 : iK ^ 3 = -iK := by linear_combination iK * iK_sq
private lemma iK_pow4 : iK ^ 4 = 1 := by linear_combination (iK ^ 2 - 1) * iK_sq
private lemma iK_pow5 : iK ^ 5 = iK := by linear_combination (iK ^ 3 - iK) * iK_sq
private lemma iK_pow6 : iK ^ 6 = -1 := by linear_combination (iK ^ 4 - iK ^ 2 + 1) * iK_sq
private lemma iK_pow7 : iK ^ 7 = -iK := by linear_combination iK * iK_pow6
private lemma iK_pow8 : iK ^ 8 = 1 := by linear_combination (iK ^ 4 + 1) * iK_pow4

private lemma iK_ne_zero : iK ≠ 0 := by
  intro h
  have hsq := iK_sq
  rw [h, zero_pow two_ne_zero] at hsq
  exact one_ne_zero (neg_eq_zero.mp hsq.symm)

private noncomputable def σ : K ≃ₐ[ℝ] K :=
  (eK.trans Complex.conjAe).trans eK.symm

private lemma σ_iK : σ iK = -iK := by
  have h : eK (σ iK) = eK (-iK) := by
    simp [σ, iK]
  exact eK.injective h

private noncomputable def u : K := 1 + 2 * iK
private noncomputable def ubar : K := 1 - 2 * iK

private lemma u_mul_ubar : u * ubar = 5 := by
  unfold u ubar
  linear_combination -4 * iK_sq

private lemma u_ne_zero : u ≠ 0 := by
  intro h
  have h5 := u_mul_ubar
  rw [h, zero_mul] at h5
  exact (by norm_num : (5 : K) ≠ 0) h5.symm

private lemma ubar_ne_zero : ubar ≠ 0 := by
  intro h
  have h5 := u_mul_ubar
  rw [h, mul_zero] at h5
  exact (by norm_num : (5 : K) ≠ 0) h5.symm

private lemma u_ne_ubar : u ≠ ubar := by
  intro h
  have h4 : (4 : K) * iK = 0 := by
    unfold u ubar at h
    linear_combination h
  exact iK_ne_zero ((mul_eq_zero.mp h4).resolve_left (by norm_num))

private lemma u_sq_ne_one : u ^ 2 ≠ 1 := by
  intro h
  have h1 : (4 : K) * (iK - 1) = 0 := by
    unfold u at h
    linear_combination h - 4 * iK_sq
  have hi1 : iK = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
  have hsq := iK_sq
  rw [hi1] at hsq
  norm_num at hsq

private lemma σ_u : σ u = ubar := by
  rw [u, ubar, map_add, map_one, map_mul, map_ofNat, σ_iK]
  ring

private lemma nonsingular_autI {x y : K} (h : E.Nonsingular x y) :
    E.Nonsingular (-x) (iK * y) := by
  rw [E_nonsingular_iff] at h ⊢
  linear_combination y ^ 2 * iK_sq - h

private noncomputable def autI [DecidableEq K] : E.Point →+ E.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y h => .some (-x) (iK * y) (nonsingular_autI h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
      · have hxy' : -x₁ = -x₂ ∧ iK * y₁ = E.negY (-x₂) (iK * y₂) := by
          rw [E_negY] at hxy ⊢
          exact ⟨congrArg Neg.neg hxy.1, by rw [hxy.2]; ring⟩
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
      · have hxy' : ¬(-x₁ = -x₂ ∧ iK * y₁ = E.negY (-x₂) (iK * y₂)) := by
          intro h
          apply hxy
          rw [E_negY] at h ⊢
          refine ⟨neg_injective h.1, ?_⟩
          have hm : iK * y₁ = iK * (-y₂) := by linear_combination h.2
          exact mul_left_cancel₀ iK_ne_zero hm
        rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hxy']
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        have hslope : E.slope (-x₁) (-x₂) (iK * y₁) (iK * y₂) =
            -iK * E.slope x₁ x₂ y₁ y₂ := by
          by_cases hx : x₁ = x₂
          · have hyne : y₁ ≠ E.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
            have hy12 : y₁ = y₂ := by
              rw [E_nonsingular_iff] at h₁ h₂
              rw [E_negY] at hyne
              have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [h₁, h₂, hx]
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
              · exact h
              · exact (hyne h).elim
            subst hx; subst hy12
            have hy0 : y₁ ≠ 0 := by
              intro h0
              apply hyne
              rw [E_negY, h0, neg_zero]
            have hiy0 : iK * y₁ ≠ 0 := mul_ne_zero iK_ne_zero hy0
            rw [E_slope_eq hy0, E_slope_eq hiy0]
            field_simp [hy0, iK_ne_zero]
            linear_combination (3 * x₁ ^ 2 - 1) * iK_sq
          · have hnx : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
            rw [E_slope_ne hx, E_slope_ne hnx]
            field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hnx]
            ring
        rw [hslope, E_addX, E_addX, E_addY, E_addY]
        refine ⟨?_, ?_⟩
        · linear_combination -(E.slope x₁ x₂ y₁ y₂) ^ 2 * iK_sq
        · linear_combination -(E.slope x₁ x₂ y₁ y₂) ^ 3 * iK * iK_sq

private noncomputable def ψ [DecidableEq K] : E.Point →+ E.Point :=
  AddMonoidHom.id E.Point + (2 : ℕ) • autI

private lemma ψ_apply [DecidableEq K] (P : E.Point) :
    ψ P = P + (autI P + autI P) := by
  simp [ψ, two_nsmul]

private noncomputable def xPsi (x : K) : K :=
  x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2

private noncomputable def yPsi (x y : K) : K :=
  y * (x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u) / (u * (u * x ^ 2 - 1) ^ 3)

private lemma double_autI_coords [DecidableEq K] {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h2 : E.Nonsingular (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2))
        (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3)),
      autI (.some x y h) + autI (.some x y h) =
        .some (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2))
          (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3)) h2 := by
  have heq : y ^ 2 = x ^ 3 - x := E_nonsingular_iff.mp h
  have hy4 : y ^ 4 = (x ^ 3 - x) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
  have hiy0 : iK * y ≠ 0 := mul_ne_zero iK_ne_zero hy
  have hne : iK * y ≠ E.negY (-x) (iK * y) := by
    rw [E_negY]
    intro hneg
    have h2 : (2 : K) * (iK * y) = 0 := by linear_combination hneg
    exact hiy0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := nonsingular_autI h) hne
  have hslope : E.slope (-x) (-x) (iK * y) (iK * y) = -iK * (3 * x ^ 2 - 1) / (2 * y) := by
    rw [E_slope_eq hiy0]
    field_simp [hy, iK_ne_zero]
    linear_combination (3 * x ^ 2 - 1) * iK_sq
  have hx2 : E.addX (-x) (-x) (E.slope (-x) (-x) (iK * y) (iK * y)) =
      -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) := by
    rw [E_addX, hslope]
    have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
    field_simp [h4y2, h2y]
    ring_nf
    simp only [iK_sq, heq]
    ring
  have hy2 : E.addY (-x) (-x) (iK * y) (E.slope (-x) (-x) (iK * y) (iK * y)) =
      iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3) := by
    rw [E_addY_eq, hx2, hslope]
    have h8y3 : (8 : K) * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
    have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
    field_simp [h8y3, h4y2, h2y]
    ring_nf
    simp only [heq, hy4]
    ring
  refine ⟨?_, ?_⟩
  · have hns := WeierstrassCurve.Affine.nonsingular_add (nonsingular_autI h) (nonsingular_autI h)
      (fun hxy => hne hxy.2)
    rwa [hx2, hy2] at hns
  · change WeierstrassCurve.Affine.Point.some (-x) (iK * y) (nonsingular_autI h) +
      WeierstrassCurve.Affine.Point.some (-x) (iK * y) (nonsingular_autI h) = _
    rw [hadd]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx2, hy2⟩

private lemma ψ_some_zero_of_eq [DecidableEq K] {x y : K} (h : E.Nonsingular x y)
    (hx : u * x ^ 2 = 1) : ψ (.some x y h) = 0 := by
  have heq : y ^ 2 = x ^ 3 - x := E_nonsingular_iff.mp h
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow two_ne_zero] at heq
    have hfac : x * (x ^ 2 - 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with hx0 | hx1
    · rw [hx0, zero_pow two_ne_zero, mul_zero] at hx
      exact zero_ne_one hx
    · have hxsq : x ^ 2 = 1 := sub_eq_zero.mp hx1
      rw [hxsq, mul_one] at hx
      have hu1 : u ^ 2 = 1 := by rw [hx]; ring
      exact u_sq_ne_one hu1
  have hxsq : x ^ 2 = ubar / 5 := by
    have h5 : (5 : K) * x ^ 2 = ubar := by
      calc (5 : K) * x ^ 2 = ubar * (u * x ^ 2) := by rw [← mul_assoc, mul_comm ubar u, u_mul_ubar]
      _ = ubar := by rw [hx, mul_one]
    exact eq_div_of_mul_eq (by norm_num) (by linear_combination h5)
  have hx4 : x ^ 4 = (ubar / 5) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hxsq]
  have hx6 : x ^ 6 = (ubar / 5) ^ 3 := by rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, hxsq]
  have hy4 : y ^ 4 = x ^ 2 * (x ^ 2 - 1) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]; ring
  obtain ⟨h2, h2eq⟩ := double_autI_coords h hy
  rw [ψ_apply, h2eq]
  have hx2 : -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) = x := by
    have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    rw [div_eq_iff h4y2]
    have h4 : x * (4 * y ^ 2) = 4 * x ^ 4 - 4 * x ^ 2 := by rw [heq]; ring
    rw [h4]
    rw [show -(x ^ 2 + 1) ^ 2 = -x ^ 4 - 2 * x ^ 2 - 1 by ring, hx4, hxsq, ubar]
    ring_nf
    simp only [iK_sq]
    ring
  have hy2 : iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3) = E.negY x y := by
    rw [E_negY]
    have h8y3 : (8 : K) * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
    rw [div_eq_iff h8y3]
    rw [show -y * (8 * y ^ 3) = -8 * y ^ 4 by ring, hy4, hx6, hx4, hxsq, ubar]
    ring_nf
    simp only [iK_sq, iK_pow3, iK_pow4]
    ring
  have hpt : WeierstrassCurve.Affine.Point.some (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2))
      (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3)) h2 =
      WeierstrassCurve.Affine.Point.some x (E.negY x y) (by rwa [hx2, hy2] at h2) := by
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx2, hy2⟩
  rw [hpt]
  have hneg : y = E.negY x (E.negY x y) := by rw [E_negY, E_negY, neg_neg]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg

private lemma ψ_some_ne_zero [DecidableEq K] {x y : K} (h : E.Nonsingular x y)
    (hx : u * x ^ 2 ≠ 1) :
    ∃ h' : E.Nonsingular (xPsi x) (yPsi x y),
      ψ (.some x y h) = .some (xPsi x) (yPsi x y) h' := by
  have heq : y ^ 2 = x ^ 3 - x := E_nonsingular_iff.mp h
  have hux : u * x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx
  by_cases hy : y = 0
  · subst hy
    have h2 : autI (.some x 0 h) + autI (.some x 0 h) = 0 := by
      change WeierstrassCurve.Affine.Point.some (-x) (iK * 0) (nonsingular_autI h) +
        WeierstrassCurve.Affine.Point.some (-x) (iK * 0) (nonsingular_autI h) = 0
      apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      rw [E_negY]
      ring
    have hxPsi : xPsi x = x := by
      unfold xPsi
      have hden : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hux
      rw [div_eq_iff hden]
      have h3 : x ^ 3 = x := by linear_combination -heq
      linear_combination (1 - u ^ 2) * (x ^ 2 + 1) * h3
    have hyPsi : yPsi x 0 = 0 := by
      unfold yPsi
      simp
    refine ⟨by rwa [hxPsi, hyPsi], ?_⟩
    rw [ψ_apply, h2, add_zero]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hxPsi.symm, hyPsi.symm⟩
  · obtain ⟨h2, h2eq⟩ := double_autI_coords h hy
    rw [ψ_apply, h2eq]
    by_cases hbar : ubar * x ^ 2 = 1
    · have hxsq : x ^ 2 = u / 5 := by
        have h5 : (5 : K) * x ^ 2 = u := by
          calc (5 : K) * x ^ 2 = u * (ubar * x ^ 2) := by rw [← mul_assoc, u_mul_ubar]
          _ = u := by rw [hbar, mul_one]
        exact eq_div_of_mul_eq (by norm_num) (by linear_combination h5)
      have hx4 : x ^ 4 = (u / 5) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hxsq]
      have hx6 : x ^ 6 = (u / 5) ^ 3 := by rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, hxsq]
      have hy4 : y ^ 4 = x ^ 2 * (x ^ 2 - 1) ^ 2 := by
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]; ring
      have hx2 : -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) = x := by
        have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        rw [div_eq_iff h4y2]
        have h4 : x * (4 * y ^ 2) = 4 * x ^ 4 - 4 * x ^ 2 := by rw [heq]; ring
        rw [h4, show -(x ^ 2 + 1) ^ 2 = -x ^ 4 - 2 * x ^ 2 - 1 by ring, hx4, hxsq, u]
        ring_nf
        simp only [iK_sq]
        ring
      have hy2 : iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3) = y := by
        have h8y3 : (8 : K) * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
        rw [div_eq_iff h8y3]
        rw [show y * (8 * y ^ 3) = 8 * y ^ 4 by ring, hy4, hx6, hx4, hxsq, u]
        ring_nf
        simp only [iK_sq, iK_pow3, iK_pow4]
        ring
      have hpt : WeierstrassCurve.Affine.Point.some (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2))
          (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3)) h2 = .some x y h := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx2, hy2⟩
      rw [hpt]
      have hne : y ≠ E.negY x y := by
        rw [E_negY]
        intro hneg
        have h2y : (2 : K) * y = 0 := by linear_combination hneg
        exact hy ((mul_eq_zero.mp h2y).resolve_left two_ne_zero)
      have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hne
      have hx3 : E.addX x x (E.slope x x y y) = xPsi x := by
        rw [E_addX, E_slope_eq hy]
        unfold xPsi
        have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
        have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        have hden : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hux
        have hlhs : ((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - x - x =
            (x ^ 4 + 2 * x ^ 2 + 1) / (4 * y ^ 2) := by
          rw [eq_div_iff h4y2]
          have hsq : ((3 * x ^ 2 - 1) / (2 * y)) ^ 2 * (4 * y ^ 2) = (3 * x ^ 2 - 1) ^ 2 := by
            rw [div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring, div_mul_cancel₀ _ h4y2]
          calc (((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - x - x) * (4 * y ^ 2)
              = ((3 * x ^ 2 - 1) / (2 * y)) ^ 2 * (4 * y ^ 2) - 8 * x * y ^ 2 := by ring
            _ = (3 * x ^ 2 - 1) ^ 2 - 8 * x * (x ^ 3 - x) := by rw [hsq, heq]
            _ = x ^ 4 + 2 * x ^ 2 + 1 := by ring
        rw [hlhs, div_eq_div_iff h4y2 hden]
        have h4y : (4 : K) * y ^ 2 = 4 * x ^ 3 - 4 * x := by rw [heq]; ring
        rw [h4y]
        have hfactor : (x ^ 4 + 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2 =
            4 * x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - u) ^ 2 := by
          rw [hx4, hxsq, u]
          ring_nf
          simp only [iK_sq, iK_pow3, iK_pow4, iK_pow5, iK_pow6]
          ring
        linear_combination hfactor
      have hy3 : E.addY x x y (E.slope x x y y) = yPsi x y := by
        rw [E_addY_eq, hx3, E_slope_eq hy]
        unfold xPsi yPsi
        have h2y : (2 : K) * y ≠ 0 := mul_ne_zero two_ne_zero hy
        have hden2 : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hux
        have hdenL : (2 : K) * y * (u * x ^ 2 - 1) ^ 2 ≠ 0 := mul_ne_zero h2y hden2
        have hdenR : u * (u * x ^ 2 - 1) ^ 3 ≠ 0 := mul_ne_zero u_ne_zero (pow_ne_zero 3 hux)
        have hlhs :
            -((3 * x ^ 2 - 1) / (2 * y) * (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) + y) =
            -((3 * x ^ 2 - 1) * (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
              2 * y ^ 2 * (u * x ^ 2 - 1) ^ 2) / (2 * y * (u * x ^ 2 - 1) ^ 2) := by
          rw [eq_div_iff hdenL]
          have hsub : (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) * (u * x ^ 2 - 1) ^ 2 =
              x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2 := by
            rw [sub_mul, div_mul_cancel₀ _ hden2]
          calc -((3 * x ^ 2 - 1) / (2 * y) * (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) + y) *
                (2 * y * (u * x ^ 2 - 1) ^ 2)
              = -(((3 * x ^ 2 - 1) / (2 * y) * (2 * y)) *
                  ((x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) * (u * x ^ 2 - 1) ^ 2) +
                  2 * y ^ 2 * (u * x ^ 2 - 1) ^ 2) := by ring
            _ = -((3 * x ^ 2 - 1) * (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
                  2 * y ^ 2 * (u * x ^ 2 - 1) ^ 2) := by rw [div_mul_cancel₀ _ h2y, hsub]
        rw [hlhs, div_eq_div_iff hdenL hdenR]
        have hcore :
            -(u * (u * x ^ 2 - 1) * ((3 * x ^ 2 - 1) * ((x ^ 2 - u) ^ 2 - (u * x ^ 2 - 1) ^ 2) +
              2 * (x ^ 2 - 1) * (u * x ^ 2 - 1) ^ 2)) =
            2 * (x ^ 2 - 1) * ((x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u)) := by
          rw [hx4, hxsq, u]
          ring_nf
          simp only [iK_sq, iK_pow3, iK_pow4, iK_pow5, iK_pow7, iK_pow8]
          ring
        have hstep :
            -((3 * x ^ 2 - 1) * (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
              2 * y ^ 2 * (u * x ^ 2 - 1) ^ 2) * (u * (u * x ^ 2 - 1) ^ 3) =
            2 * y ^ 2 * (u * x ^ 2 - 1) ^ 2 *
              ((x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u)) := by
          rw [heq]
          linear_combination x * (u * x ^ 2 - 1) ^ 2 * hcore
        linear_combination hstep
      refine ⟨?_, ?_⟩
      · have hns := WeierstrassCurve.Affine.nonsingular_add h h (fun hxy => hne hxy.2)
        rwa [hx3, hy3] at hns
      · rw [hadd]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3, hy3⟩
    · have hfac_id : (5 : K) * x ^ 4 - 2 * x ^ 2 + 1 = (u * x ^ 2 - 1) * (ubar * x ^ 2 - 1) := by
        unfold u ubar
        linear_combination 4 * x ^ 4 * iK_sq
      have h5 : (5 : K) * x ^ 4 - 2 * x ^ 2 + 1 ≠ 0 := by
        rw [hfac_id]
        exact mul_ne_zero hux (sub_ne_zero.mpr hbar)
      have h4y2 : (4 : K) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
      have hxdiff_eq : x - -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) =
          (5 * x ^ 4 - 2 * x ^ 2 + 1) / (4 * y ^ 2) := by
        rw [eq_div_iff h4y2]
        calc (x - -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) * (4 * y ^ 2)
            = 4 * x * y ^ 2 + (x ^ 2 + 1) ^ 2 / (4 * y ^ 2) * (4 * y ^ 2) := by ring
          _ = 4 * x * (x ^ 3 - x) + (x ^ 2 + 1) ^ 2 := by rw [div_mul_cancel₀ _ h4y2, heq]
          _ = 5 * x ^ 4 - 2 * x ^ 2 + 1 := by ring
      have hxdiff : x ≠ -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) := by
        intro heqx
        have hz : (5 * x ^ 4 - 2 * x ^ 2 + 1) / (4 * y ^ 2) = 0 := by
          rw [← hxdiff_eq, sub_eq_zero.mpr heqx]
        exact h5 ((div_eq_zero_iff.mp hz).resolve_right h4y2)
      have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h) (h₂ := h2) hxdiff
      have h2y5 : (2 : K) * y * (5 * x ^ 4 - 2 * x ^ 2 + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hy) h5
      have hslope_eq :
          E.slope x (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) y
            (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3)) =
          (8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
            (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1)) := by
        rw [E_slope_ne hxdiff, hxdiff_eq]
        have hy4 : y ^ 4 = (x ^ 3 - x) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
        have h8y3 : (8 : K) * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
        have hnum : y - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3) =
            (8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) / (8 * y ^ 3) := by
          rw [eq_div_iff h8y3, sub_mul, div_mul_cancel₀ _ h8y3,
            show y * (8 * y ^ 3) = 8 * y ^ 4 by ring, hy4]
        rw [hnum, div_div_div_eq, div_eq_div_iff (mul_ne_zero h8y3 h5) h2y5]
        ring
      have hx3 : E.addX x (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2))
          (E.slope x (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) y
            (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3))) = xPsi x := by
        rw [E_addX, hslope_eq]
        unfold xPsi
        have hden : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hux
        have h4y2D2 : (4 : K) * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2 ≠ 0 :=
          mul_ne_zero h4y2 (pow_ne_zero 2 h5)
        have hlhs :
            ((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1))) ^ 2 -
              x - -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2) =
            ((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) ^ 2 -
              4 * x * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2 +
              (x ^ 2 + 1) ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) /
              (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) := by
          rw [eq_div_iff h4y2D2]
          have hsq1 : ((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
              (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1))) ^ 2 *
              (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) =
              (8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) ^ 2 := by
            rw [div_pow, show (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1)) ^ 2 =
              4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2 by ring, div_mul_cancel₀ _ h4y2D2]
          have hsq2 : (x ^ 2 + 1) ^ 2 / (4 * y ^ 2) *
              (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) =
              (x ^ 2 + 1) ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2 := by
            rw [← mul_assoc, div_mul_cancel₀ _ h4y2]
          calc (((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                  (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1))) ^ 2 -
                x - -(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) *
                (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2)
              = ((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                  (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1))) ^ 2 *
                  (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) -
                4 * x * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2 +
                (x ^ 2 + 1) ^ 2 / (4 * y ^ 2) *
                  (4 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) ^ 2) := by ring
            _ = _ := by rw [hsq1, hsq2]
        rw [hlhs, div_eq_div_iff h4y2D2 hden, heq, u]
        ring_nf
        simp only [iK_sq, iK_pow3, iK_pow4]
        ring
      have hy3 : E.addY x (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) y
          (E.slope x (-(x ^ 2 + 1) ^ 2 / (4 * y ^ 2)) y
            (iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1) / (8 * y ^ 3))) = yPsi x y := by
        rw [E_addY_eq, hx3, hslope_eq]
        unfold xPsi yPsi
        have hden2 : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hux
        have hdenL : (2 : K) * y * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2 ≠ 0 :=
          mul_ne_zero h2y5 hden2
        have hdenR : u * (u * x ^ 2 - 1) ^ 3 ≠ 0 := mul_ne_zero u_ne_zero (pow_ne_zero 3 hux)
        have hlhs :
            -((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1)) *
                (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) + y) =
            -((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) *
                (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
              2 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2) /
              (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2) := by
          rw [eq_div_iff hdenL]
          have hsub : (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) * (u * x ^ 2 - 1) ^ 2 =
              x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2 := by
            rw [sub_mul, div_mul_cancel₀ _ hden2]
          calc -((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                  (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1)) *
                  (x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) + y) *
                (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2)
              = -(((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) /
                    (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1)) *
                    (2 * y * (5 * x ^ 4 - 2 * x ^ 2 + 1))) *
                  ((x * (x ^ 2 - u) ^ 2 / (u * x ^ 2 - 1) ^ 2 - x) * (u * x ^ 2 - 1) ^ 2) +
                2 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ h2y5, hsub]
        rw [hlhs, div_eq_div_iff hdenL hdenR]
        have hcore :
            -((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) *
                (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
              2 * (x ^ 3 - x) * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2) *
                (u * (u * x ^ 2 - 1)) =
            2 * (x ^ 3 - x) * (5 * x ^ 4 - 2 * x ^ 2 + 1) *
              ((x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u)) := by
          rw [u]
          ring_nf
          simp only [iK_sq, iK_pow3, iK_pow4, iK_pow5]
          ring
        have hstep :
            -((8 * (x ^ 3 - x) ^ 2 - iK * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) *
                (x * (x ^ 2 - u) ^ 2 - x * (u * x ^ 2 - 1) ^ 2) +
              2 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2) *
                (u * (u * x ^ 2 - 1) ^ 3) =
            2 * y ^ 2 * (5 * x ^ 4 - 2 * x ^ 2 + 1) * (u * x ^ 2 - 1) ^ 2 *
              ((x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u)) := by
          rw [heq]
          linear_combination (u * x ^ 2 - 1) ^ 2 * hcore
        linear_combination hstep
      refine ⟨?_, ?_⟩
      · have hns := WeierstrassCurve.Affine.nonsingular_add h h2 (fun hxy => hxdiff hxy.1)
        rwa [hx3, hy3] at hns
      · rw [hadd]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx3, hy3⟩

private lemma mem_ker_ψ_iff [DecidableEq K] (P : E.Point) :
    P ∈ ψ.ker ↔ P = 0 ∨ ∃ x y h, P = .some x y h ∧ u * x ^ 2 = 1 := by
  cases P with
  | zero =>
    change (0 : E.Point) ∈ ψ.ker ↔ _
    simp only [AddMonoidHom.mem_ker, map_zero, true_iff]
    exact Or.inl rfl
  | some x y h =>
    simp only [AddMonoidHom.mem_ker]
    constructor
    · intro h0
      right
      refine ⟨x, y, h, rfl, ?_⟩
      by_contra hne
      obtain ⟨h', heq⟩ := ψ_some_ne_zero h hne
      rw [heq] at h0
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
    · rintro (h0 | ⟨x', y', h', hpeq, hx⟩)
      · exact (WeierstrassCurve.Affine.Point.some_ne_zero _ h0).elim
      · simp only [WeierstrassCurve.Affine.Point.some.injEq] at hpeq
        rcases hpeq with ⟨rfl, rfl⟩
        exact ψ_some_zero_of_eq h hx

private lemma exists_sq_eq (c : K) : ∃ r : K, r ^ 2 = c := by
  let p : Polynomial K := X ^ 2 - C c
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      unfold p
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat), hnat]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨r, ?_⟩
  simp only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact hr

private lemma ker_ψ_finite [DecidableEq K] : (ψ.ker : Set E.Point).Finite := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_sq_eq u⁻¹
  obtain ⟨y₀, hy₀⟩ := exists_sq_eq (x₀ ^ 3 - x₀)
  obtain ⟨y₁, hy₁⟩ := exists_sq_eq ((-x₀) ^ 3 - (-x₀))
  have hsub : (ψ.ker : Set E.Point) ⊆
      ({0} : Set E.Point) ∪
      {P : E.Point | ∃ (x : K) (y : K) (h : E.Nonsingular x y),
        x ∈ ({x₀, -x₀} : Finset K) ∧ y ∈ ({y₀, -y₀, y₁, -y₁} : Finset K) ∧
        P = .some x y h} := by
    intro P hP
    rcases (mem_ker_ψ_iff P).mp hP with rfl | ⟨x, y, h, rfl, hux⟩
    · exact Or.inl rfl
    · right
      refine ⟨x, y, h, ?_, ?_, rfl⟩
      · have hxsq : x ^ 2 = x₀ ^ 2 := by
          rw [hx₀]
          exact eq_inv_of_mul_eq_one_right hux
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl <;> simp
      · have heq : y ^ 2 = x ^ 3 - x := E_nonsingular_iff.mp h
        have hxsq : x ^ 2 = x₀ ^ 2 := by
          rw [hx₀]
          exact eq_inv_of_mul_eq_one_right hux
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl
        · have hysq : y ^ 2 = y₀ ^ 2 := by rw [heq, hy₀]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with rfl | rfl <;> simp
        · have hysq : y ^ 2 = y₁ ^ 2 := by rw [heq, hy₁]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with rfl | rfl <;> simp
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.union (Set.finite_singleton 0) ?_
  have hfin_pairs : ({x₀, -x₀} : Set K) ×ˢ ({y₀, -y₀, y₁, -y₁} : Set K) |>.Finite :=
    Set.Finite.prod (by simp) (by simp)
  have hmap : {P : E.Point | ∃ (x : K) (y : K) (h : E.Nonsingular x y),
      x ∈ ({x₀, -x₀} : Finset K) ∧ y ∈ ({y₀, -y₀, y₁, -y₁} : Finset K) ∧
      P = .some x y h} ⊆
      (fun p : K × K => if h : E.Nonsingular p.1 p.2 then WeierstrassCurve.Affine.Point.some p.1 p.2 h else 0) ''
        (({x₀, -x₀} : Set K) ×ˢ ({y₀, -y₀, y₁, -y₁} : Set K)) := by
    rintro P ⟨x, y, h, hx, hy, rfl⟩
    refine ⟨(x, y), ⟨by simpa using hx, by simpa using hy⟩, ?_⟩
    simp [h]
  exact (hfin_pairs.image _).subset hmap

private lemma ψ_surjective [DecidableEq K] : Function.Surjective ψ := by
  intro Q
  cases Q with
  | zero => exact ⟨0, map_zero ψ⟩
  | some xQ yQ hQ =>
    let p : Polynomial K := X * (X ^ 2 - C u) ^ 2 - C xQ * (C u * X ^ 2 - 1) ^ 2
    have hcoeff5 : p.coeff 5 = 1 := by
      unfold p
      have hexp : (X : Polynomial K) * (X ^ 2 - C u) ^ 2 - C xQ * (C u * X ^ 2 - 1) ^ 2 =
          X ^ 5 - C (xQ * u ^ 2) * X ^ 4 - C (2 * u) * X ^ 3 +
          C (2 * xQ * u) * X ^ 2 + C (u ^ 2) * X - C xQ := by
        simp only [map_mul, map_pow, map_ofNat]
        ring
      rw [hexp]
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hdeg : p.degree ≠ 0 := by
      intro h0
      have hle : p.natDegree ≤ 0 := by
        by_cases hp0 : p = 0
        · rw [hp0]; simp
        · rw [Polynomial.degree_eq_natDegree hp0] at h0
          exact le_of_eq (Nat.cast_injective h0)
      have h5 := Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < 5 by omega)
      rw [hcoeff5] at h5
      exact one_ne_zero h5
    obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root p hdeg
    simp only [p, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
      sub_eq_zero] at hxroot
    have hux : u * x ^ 2 ≠ 1 := by
      intro h1
      have h0 : x * (x ^ 2 - u) ^ 2 = 0 := by
        rw [hxroot, h1, sub_self, zero_pow two_ne_zero, mul_zero]
      rcases mul_eq_zero.mp h0 with hx0 | hxu
      · rw [hx0, zero_pow two_ne_zero, mul_zero] at h1
        exact zero_ne_one h1
      · have hxsq : x ^ 2 = u := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hxu)
        rw [hxsq, ← sq] at h1
        exact u_sq_ne_one h1
    have hxPsi : xPsi x = xQ := by
      unfold xPsi
      have hden : (u * x ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hux)
      rw [div_eq_iff hden]
      exact hxroot
    obtain ⟨y, hy⟩ := exists_sq_eq (x ^ 3 - x)
    have hns : E.Nonsingular x y := E_nonsingular_iff.mpr hy
    obtain ⟨h', hψeq⟩ := ψ_some_ne_zero hns hux
    have hX : xPsi x = xQ := hxPsi
    have hor := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h') (h₂ := hQ)).mp hX
    rw [← hψeq] at hor
    rcases hor with h1 | h2
    · exact ⟨.some x y hns, h1⟩
    · refine ⟨-(.some x y hns), ?_⟩
      rw [map_neg, h2, neg_neg]

private lemma isIsogeny_ψ [DecidableEq K] : OMA.S_mo_320592.IsIsogeny ψ := by
  refine ⟨ψ_surjective, ker_ψ_finite, ?_⟩
  let px : Polynomial (Polynomial K) := C (X * (X ^ 2 - C u) ^ 2)
  let qx : Polynomial (Polynomial K) := C ((C u * X ^ 2 - 1) ^ 2)
  let py : Polynomial (Polynomial K) :=
    X * C ((X ^ 2 - C u) * (C u * X ^ 4 + C (3 * u ^ 2 - 5) * X ^ 2 + C u))
  let qy : Polynomial (Polynomial K) := C (C u * (C u * X ^ 2 - 1) ^ 3)
  refine ⟨px, qx, py, qy, ?_⟩
  intro x y h hne
  have hux : u * x ^ 2 ≠ 1 := by
    intro h1
    exact hne (ψ_some_zero_of_eq h h1)
  have hux' : u * x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hux
  have hpx : px.evalEval x y = x * (x ^ 2 - u) ^ 2 := by
    simp [px, Polynomial.evalEval]
  have hqx : qx.evalEval x y = (u * x ^ 2 - 1) ^ 2 := by
    simp [qx, Polynomial.evalEval]
  have hpy : py.evalEval x y = y * ((x ^ 2 - u) * (u * x ^ 4 + (3 * u ^ 2 - 5) * x ^ 2 + u)) := by
    simp [py, Polynomial.evalEval]
    ring
  have hqy : qy.evalEval x y = u * (u * x ^ 2 - 1) ^ 3 := by
    simp [qy, Polynomial.evalEval]
  refine ⟨?_, ?_, ?_⟩
  · rw [hqx]
    exact pow_ne_zero 2 hux'
  · rw [hqy]
    exact mul_ne_zero u_ne_zero (pow_ne_zero 3 hux')
  · obtain ⟨h', hψ⟩ := ψ_some_ne_zero h hux
    have hxdiv : px.evalEval x y / qx.evalEval x y = xPsi x := by
      rw [hpx, hqx, xPsi]
    have hydiv : py.evalEval x y / qy.evalEval x y = yPsi x y := by
      rw [hpy, hqy, yPsi]
      ring
    refine ⟨by rwa [hxdiv, hydiv], ?_⟩
    rw [hψ]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hxdiv.symm, hydiv.symm⟩

private lemma not_galois_invariant [DecidableEq K] :
    ¬ (∀ (τ : K ≃ₐ[ℝ] K) (P : E.Point), P ∈ ψ.ker →
        WeierstrassCurve.Affine.Point.map τ.toAlgHom P ∈ ψ.ker) := by
  intro hinv
  obtain ⟨x₀, hx₀⟩ := exists_sq_eq u⁻¹
  obtain ⟨y₀, hy₀⟩ := exists_sq_eq (x₀ ^ 3 - x₀)
  have hns : E.Nonsingular x₀ y₀ := E_nonsingular_iff.mpr hy₀
  have hux₀ : u * x₀ ^ 2 = 1 := by
    rw [hx₀]
    exact mul_inv_cancel₀ u_ne_zero
  have hmem : WeierstrassCurve.Affine.Point.some x₀ y₀ hns ∈ ψ.ker :=
    (mem_ker_ψ_iff _).mpr (Or.inr ⟨x₀, y₀, hns, rfl, hux₀⟩)
  have hmap := hinv σ (.some x₀ y₀ hns) hmem
  rw [WeierstrassCurve.Affine.Point.map_some] at hmap
  rcases (mem_ker_ψ_iff _).mp hmap with h0 | ⟨x', y', h', heq, hux'⟩
  · exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
  · simp only [WeierstrassCurve.Affine.Point.some.injEq] at heq
    rcases heq with ⟨hx', _⟩
    have hσxsq : (σ x₀) ^ 2 = ubar⁻¹ := by
      calc
        (σ x₀) ^ 2 = σ (x₀ ^ 2) := (map_pow σ x₀ 2).symm
        _ = σ u⁻¹ := by rw [hx₀]
        _ = (σ u)⁻¹ := map_inv₀ σ u
        _ = ubar⁻¹ := by rw [σ_u]
    have hmul : u * ubar⁻¹ = 1 := by
      rw [← hσxsq]
      simpa [← hx'] using hux'
    have hu_eq : u = ubar := by
      have := congrArg (fun t => t * ubar) hmul
      simpa [mul_assoc, inv_mul_cancel₀ ubar_ne_zero] using this
    exact u_ne_ubar hu_eq

end OMA_mo_320592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320592.main) := by
  intro hmain
  let : DecidableEq (AlgebraicClosure ℝ) := Classical.decEq (AlgebraicClosure ℝ)
  have hinv := hmain ℝ OMA_mo_320592.E₀ OMA_mo_320592.ψ.ker
    OMA_mo_320592.ker_ψ_finite
    ⟨OMA_mo_320592.E₀, OMA_mo_320592.E₀_isElliptic, OMA_mo_320592.ψ,
      OMA_mo_320592.isIsogeny_ψ, rfl⟩
  exact OMA_mo_320592.not_galois_invariant hinv
