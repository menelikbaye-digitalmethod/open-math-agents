import OMAStatements.S_mo_369132
import Mathlib

/-! A counterexample to MathOverflow 369132 over the real Laurent series field.

For the cubic X³ + tY³ + t²Z³ = 0 the orders of the three nonzero terms
are distinct modulo three, so the curve has no rational point. A cubic
point whose coordinates are linearly independent over the ground field
gives a nontrivial degree-zero class. Every cubic point has normal closure
with group S₃ because the ground field admits no normal cubic extension.
The latter fact follows by lifting a simple real root of a rescaled cubic.

Source: https://mathoverflow.net/questions/369132
Credit: @Cameron-Lyons
-/

namespace OMA.S_mo_369132

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The equation X³ + tY³ + t²Z³. -/
noncomputable def diagonalCubic (t : K) : MvPolynomial (Fin 3) K :=
  X 0 ^ 3 + C t * X 1 ^ 3 + C (t ^ 2) * X 2 ^ 3

/-- A cubic root of t supplies a degree-three point whose coordinates satisfy
no ground-field linear relation. -/
theorem cubicPoint_on_no_line (t c : K) (u : L)
    (hc : c ^ 3 = -2) (hc0 : c ≠ 0) (hu : u ^ 3 = algebraMap K L t)
    (hdegree : (minpoly K u).natDegree = 3) :
    IsPoint (diagonalCubic t) ![algebraMap K L c * u ^ 2, u, 1] ∧
    ¬ OnGroundFieldLine (K := K) ![algebraMap K L c * u ^ 2, u, 1] := by
  constructor
  · constructor
    · intro h
      have h1 : (1 : L) = 0 := congrFun h 2
      exact one_ne_zero h1
    · have hc' : (algebraMap K L c) ^ 3 = -2 := by
        rw [← map_pow, hc, map_neg, map_ofNat]
      simp [diagonalCubic, mul_pow]
      rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, hc', hu]
      ring
  · rintro ⟨v, hv, hline⟩
    have hpow : LinearIndependent K (fun i : Fin 3 => u ^ (i : ℕ)) := by
      rw [← hdegree]
      exact linearIndependent_pow u
    let w : Fin 3 → K := ![v 2, v 1, v 0 * c]
    have hw : ∑ i : Fin 3, w i • (u ^ (i : ℕ)) = 0 := by
      simp [Fin.sum_univ_three, w, Algebra.smul_def]
      simp [Fin.sum_univ_three] at hline
      linear_combination hline
    have hw0 := Fintype.linearIndependent_iff.mp hpow w hw
    have hzero : v 0 * c = 0 := hw0 2
    have hone : v 1 = 0 := hw0 1
    have htwo : v 2 = 0 := hw0 0
    apply hv
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp hzero).resolve_right hc0
    · exact hone
    · exact htwo

end OMA.S_mo_369132

namespace PointlessCubic

variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))

private theorem vanishing_pair {a b x y : F} {i j : ℤ}
    (ha : v a = i) (hb : v b = j) (different : ¬ (3 : ℤ) ∣ i - j)
    (he : v (a * x ^ 3) = v (b * y ^ 3)) : x = 0 ∧ y = 0 := by
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  by_cases hx : x = 0
  · refine ⟨hx, ?_⟩
    have zero : b * y ^ 3 = 0 := v.top_iff.mp (by simpa only [hx, zero_pow (by decide : 3 ≠ 0), mul_zero, v.map_zero] using he.symm)
    simpa [hb'] using zero
  · have hy : y ≠ 0 := by
      intro h
      have zero : a * x ^ 3 = 0 := v.top_iff.mp (by simpa only [h, zero_pow (by decide : 3 ≠ 0), mul_zero, v.map_zero] using he)
      exact (mul_ne_zero ha' (pow_ne_zero _ hx)) zero
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hy)
    simp only [v.map_mul, v.map_pow, ha, hb, ← hs, ← hr, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, WithTop.coe_inj, nsmul_eq_mul, Nat.cast_ofNat] at he
    omega

/-- At any point of the cubic over an integer-valued field, the parameter's order must be a multiple of three. -/
theorem trivial_zero_of_not_dvd_order {t x y z : F} {e : ℤ} (ht : v t = e)
    (he : ¬ (3 : ℤ) ∣ e) (h : x ^ 3 + t * y ^ 3 + t ^ 2 * z ^ 3 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have ho : v (1 : F) = ((0 : ℤ) : WithTop ℤ) := by simp
  have ht₂ : v (t ^ 2) = ((2 * e : ℤ) : WithTop ℤ) := by
    simp only [v.map_pow, ht, ← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  have eq : v (1 * x ^ 3 + t * y ^ 3) = v (t ^ 2 * z ^ 3) := by
    rw [one_mul, eq_neg_of_add_eq_zero_left h, v.map_neg]
  rcases lt_trichotomy (v (1 * x ^ 3)) (v (t * y ^ 3)) with lt | eqv | gt
  · obtain ⟨hx, hz⟩ := vanishing_pair v ho ht₂ (by omega) ((v.map_add_eq_of_lt_left lt).symm.trans eq)
    exact ⟨hx, by simpa [hx, hz, hn] using h, hz⟩
  · obtain ⟨hx, hy⟩ := vanishing_pair v ho ht (by omega) eqv
    exact ⟨hx, hy, by simpa [hx, hy, hn] using h⟩
  · obtain ⟨hy, hz⟩ := vanishing_pair v ht ht₂ (by omega) ((v.map_add_eq_of_lt_right gt).symm.trans eq)
    exact ⟨by simpa [hy, hz] using h, hy, hz⟩

end PointlessCubic

namespace OMA.S_mo_369132
open MvPolynomial

/-- The diagonal cubic with nonzero parameter is smooth over every characteristic-zero field. -/
theorem diagonalCubic_smooth {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) :
    IsSmoothPlaneCubic (diagonalCubic t) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hzero := congrArg (MvPolynomial.aeval (![1, 0, 0] : Fin 3 → K)) h
    simp [diagonalCubic] at hzero
  · exact ((isHomogeneous_X_pow 0 3).add (isHomogeneous_C_mul_X_pow t 1 3)).add
      (isHomogeneous_C_mul_X_pow (t ^ 2) 2 3)
  · intro p hp
    have ht' : algebraMap K (AlgebraicClosure K) t ≠ 0 := (map_ne_zero _).mpr ht
    by_contra! h
    apply hp.1
    funext i
    fin_cases i
    · have h0 := h 0
      simpa [diagonalCubic, pderiv_C_mul, pderiv_pow, pderiv_X] using h0
    · have h1 := h 1
      simpa [diagonalCubic, pderiv_C_mul, pderiv_pow, pderiv_X, ht'] using h1
    · have h2 := h 2
      simpa [diagonalCubic, pderiv_C_mul, pderiv_pow, pderiv_X, ht'] using h2

end OMA.S_mo_369132

namespace PointlessCubic

open IntermediateField Module

private def embeddingAction (K E N : Type*) [Field K] [Field E] [Field N] [Algebra K E] [Algebra K N] :
    (N ≃ₐ[K] N) →* Equiv.Perm (E →ₐ[K] N) where
  toFun σ := {
    toFun := fun f => σ.toAlgHom.comp f
    invFun := fun f => σ.symm.toAlgHom.comp f
    left_inv := fun f => by ext x; exact σ.symm_apply_apply (f x)
    right_inv := fun f => by ext x; exact σ.apply_symm_apply (f x) }
  map_one' := by ext f x; rfl
  map_mul' := by intro σ τ; ext f x; rfl

private theorem embeddingAction_injective (K E N : Type*) [Field K] [Field E] [Field N]
    [Algebra K E] [Algebra K N] [Algebra.IsAlgebraic K E] [h : IsNormalClosure K E N] :
    Function.Injective (embeddingAction K E N) := by
  intro σ τ eq
  let S : IntermediateField K N := {
    __ := σ.toRingHom.eqLocusField τ.toRingHom
    algebraMap_mem' := fun r => (σ.commutes r).trans (τ.commutes r).symm }
  have all : (⊤ : IntermediateField K N) ≤ S := by
    rw [← (Algebra.IsAlgebraic.isNormalClosure_iff.mp h).2, normalClosure_def, iSup_le_iff]
    rintro f _ ⟨x, rfl⟩
    exact congrArg (fun (p : Equiv.Perm (E →ₐ[K] N)) => p f x) eq
  ext x
  exact all (show x ∈ (⊤ : IntermediateField K N) from trivial)

/-- A separable nonnormal cubic has full symmetric normal-closure group. -/
theorem hasS3Closure_of_not_normal {K : Type*} [Field K] [PerfectField K]
    (E : IntermediateField K (AlgebraicClosure K))
    (degree : finrank K E = 3) (hn : ¬ Normal K E) : OMA.S_mo_369132.HasS3Closure E := by
  classical
  let : FiniteDimensional K E := .of_finrank_pos (by omega)
  let : Nonempty (E →ₐ[K] AlgebraicClosure K) := ⟨E.val⟩
  let N := normalClosure K E (AlgebraicClosure K)
  have e3 : Nat.card (E →ₐ[K] N) = 3 := by
    rw [Nat.card_congr (normalClosure.algHomEquiv K E (AlgebraicClosure K)),
      ← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable, degree]
  have six : Nat.card (Equiv.Perm (E →ₐ[K] N)) = 6 := by rw [Nat.card_perm, e3]; decide
  have n_big : 3 < finrank K N := by
    by_contra! h
    apply hn
    apply IntermediateField.normal_iff_normalClosure_eq.mpr
    exact (IntermediateField.eq_of_le_of_finrank_le E.le_normalClosure (degree.symm ▸ h)).symm
  have mult := Module.finrank_mul_finrank K E N
  rw [degree] at mult
  have large : 6 ≤ Nat.card (N ≃ₐ[K] N) := by
    rw [IsGalois.card_aut_eq_finrank]; omega
  let aut := MulEquiv.ofBijective (embeddingAction K E N)
    ((embeddingAction_injective K E N).bijective_of_nat_card_le (six ▸ large))
  let equiv := Fintype.equivFinOfCardEq (α := E →ₐ[K] N) (by simpa only [Fintype.card_eq_nat_card] using e3)
  exact ⟨inferInstance, ⟨aut.trans equiv.permCongrHom⟩⟩

end PointlessCubic

namespace OMA.S_mo_369132

open Polynomial IntermediateField

/-- A residue cube root of −2 produces a cubic point on no ground-field line. -/
theorem exists_cubic_point_on_no_line_over {R : Type*} [Field R] [CharZero R]
    (a : R) (ha : a ^ 3 = -2) :
    ∃ E : IntermediateField (LaurentSeries R) (AlgebraicClosure (LaurentSeries R)),
      Module.finrank (LaurentSeries R) E = 3 ∧
        ∃ p : Fin 3 → E, IsPoint (diagonalCubic (HahnSeries.single (1 : ℤ) (1 : R))) p ∧
          ¬ OnGroundFieldLine (K := LaurentSeries R) p := by
  let K := LaurentSeries R
  let t : K := HahnSeries.single 1 1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t)
    (by decide : 0 < 3)
  have hirr : Irreducible (X ^ 3 - C t) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro b hb
    have ho := congrArg HahnSeries.order hb
    change (b ^ 3).order = (HahnSeries.single (1 : ℤ) (1 : R)).order at ho
    rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at ho
    omega
  have hmin : X ^ 3 - C t = minpoly K u :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hu]) (monic_X_pow_sub_C t (by decide))
  have hdeg : (minpoly K u).natDegree = 3 := by rw [← hmin, natDegree_X_pow_sub_C]
  let E := K⟮u⟯
  let w : E := AdjoinSimple.gen K u
  have hw : w ^ 3 = algebraMap K E t := by
    apply Subtype.ext
    exact hu
  have hdeg' : (minpoly K w).natDegree = 3 := by
    change (minpoly K (AdjoinSimple.gen K u)).natDegree = 3
    rw [IntermediateField.minpoly_gen]
    exact hdeg
  let c : K := algebraMap R K a
  have hc : c ^ 3 = -2 := by
    dsimp [c]
    rw [← map_pow, ha, map_neg, map_ofNat]
  have hc0 : c ≠ 0 := by
    apply (map_ne_zero (algebraMap R K)).mpr
    intro h
    norm_num [h] at ha
  refine ⟨E, (adjoin.finrank (Algebra.IsIntegral.isIntegral u)).trans hdeg,
    ![algebraMap K E c * w ^ 2, w, 1], ?_⟩
  exact cubicPoint_on_no_line t c w hc hc0 hw hdeg'


/-- No projective point exists over the Laurent-series ground field. -/
theorem no_laurent_point_over (R : Type*) [Field R] :
    ¬ ∃ p : Fin 3 → LaurentSeries R,
      IsPoint (diagonalCubic (HahnSeries.single (1 : ℤ) (1 : R))) p := by
  rintro ⟨p, hp, hzero⟩
  have h : p 0 ^ 3 + HahnSeries.single (1 : ℤ) (1 : R) * p 1 ^ 3 +
      (HahnSeries.single (1 : ℤ) (1 : R)) ^ 2 * p 2 ^ 3 = 0 := by
    simpa [diagonalCubic] using hzero
  have hv : HahnSeries.addVal ℤ R (HahnSeries.single 1 1) = ((1 : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
  obtain ⟨h0, h1, h2⟩ := PointlessCubic.trivial_zero_of_not_dvd_order
    (HahnSeries.addVal ℤ R) hv (by decide) h
  apply hp
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A characteristic-zero residue field in universe u with a cube root of −2 gives the
counterexample whenever its Laurent-series field admits no normal cubic extension. -/
theorem disproof_of_no_normal_extension.{v} (R : Type v) [Field R] [CharZero R]
    (a : R) (ha : a ^ 3 = -2)
    (hn : ∀ E : IntermediateField (LaurentSeries R) (AlgebraicClosure (LaurentSeries R)),
      Module.finrank (LaurentSeries R) E = 3 → ¬ Normal (LaurentSeries R) E) :
    ¬ (type_of% @OMA.S_mo_369132.main.{v}) := by
  let : CharZero (LaurentSeries R) := charZero_of_injective_algebraMap
    (algebraMap R (LaurentSeries R)).injective
  have hs : IsSmoothPlaneCubic (diagonalCubic (HahnSeries.single (1 : ℤ) (1 : R))) :=
    diagonalCubic_smooth (HahnSeries.single_ne_zero one_ne_zero)
  intro h
  obtain ⟨E, hdim, p, hp, hline⟩ := exists_cubic_point_on_no_line_over a ha
  apply hline (h (LaurentSeries R) _ hs (no_laurent_point_over R) _ E hdim p hp)
  intro L hL _
  exact PointlessCubic.hasS3Closure_of_not_normal L hL (hn L hL)

/-- A cube root of −2 in any universe lift of the reals. -/
theorem exists_real_cube_root_neg_two.{v} : ∃ a : ULift.{v} ℝ, a ^ 3 = -2 := by
  refine ⟨⟨-((2 : ℝ) ^ ((3 : ℝ)⁻¹))⟩, ?_⟩
  apply ULift.ext
  change (-((2 : ℝ) ^ ((3 : ℝ)⁻¹))) ^ 3 = -2
  simpa [Odd.neg_pow (by decide : Odd 3)] using
    congrArg Neg.neg (Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) (by decide : 3 ≠ 0))

end OMA.S_mo_369132

namespace PointlessCubic

open Polynomial IntermediateField Module

private theorem square_of_square_in_cubic {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hd : finrank K E = 3) {d : K} {s : E} (hs : algebraMap K E d = s ^ 2) :
    ∃ r : K, r ^ 2 = d := by
  classical
  let : FiniteDimensional K E := .of_finrank_pos (by omega)
  by_cases hz : d = 0
  · exact ⟨0, by simp [hz]⟩
  have hn := congrArg (Algebra.norm K) hs
  rw [Algebra.norm_algebraMap, hd, map_pow] at hn
  refine ⟨Algebra.norm K s / d, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hz), ← hn]
  ring

/-- A normal cubic extension in characteristic zero supplies an irreducible depressed cubic
whose discriminant has a square root in the ground field. -/
theorem exists_depressed_cubic_of_normal {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Normal K E] (hd : finrank K E = 3) :
    ∃ p q r : K, Irreducible (X ^ 3 + C p * X + C q) ∧
      (p ≠ 0 ∨ q ≠ 0) ∧ r ^ 2 = -4 * p ^ 3 - 27 * q ^ 2 := by
  classical
  let : FiniteDimensional K E := .of_finrank_pos (by omega)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K E
  let a : K := Algebra.trace K E x / 3
  let y : E := x - algebraMap K E a
  have hygen : K⟮y⟯ = ⊤ := by
    apply top_unique
    rw [← hx, adjoin_simple_le_iff]
    exact (sub_add_cancel x (algebraMap K E a)) ▸
      (K⟮y⟯.add_mem (mem_adjoin_simple_self K y) (K⟮y⟯.algebraMap_mem a))
  let f := minpoly K y
  have hyi := IsIntegral.of_finite K y
  have hdeg : f.natDegree = 3 := by
    rw [← adjoin.finrank hyi, hygen, finrank_top', hd]
  have htrace : Algebra.trace K E y = 0 := by
    rw [show y = x - algebraMap K E a from rfl, map_sub, Algebra.trace_algebraMap, hd, nsmul_eq_mul]
    dsimp [a]
    ring
  have h2 : f.coeff 2 = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hygen, IntermediateField.finrank_top] at htrace
    simpa [f, nextCoeff, hdeg] using htrace
  have h3 : f.coeff 3 = 1 := by
    rw [← hdeg]
    exact (minpoly.monic hyi).coeff_natDegree
  let p := f.coeff 1
  let q := f.coeff 0
  let P : Cubic K := ⟨1, 0, p, q⟩
  have he : P.toPoly = f := by
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
    simp [P, Cubic.toPoly, p, q, Finset.sum_range_succ, h2, h3]
    ring
  have hirr : Irreducible (X ^ 3 + C p * X + C q) := by
    have hI : Irreducible P.toPoly := he ▸ minpoly.irreducible hyi
    simpa [P, Cubic.toPoly] using hI
  have hsplit : (P.toPoly.map (algebraMap K E)).Splits := by
    rw [he]
    exact (inferInstance : Normal K E).splits y
  have hP : P.a ≠ 0 := one_ne_zero
  obtain ⟨x₁, x₂, x₃, hroots⟩ := (Cubic.splits_iff_roots_eq_three hP).mp hsplit
  obtain ⟨r, hr⟩ := square_of_square_in_cubic hd (Cubic.discr_eq_prod_three_roots hP hroots)
  refine ⟨p, q, r, hirr, ?_, ?_⟩
  · by_contra! h
    simp [h.1, h.2] at hirr
    exact not_irreducible_pow (by decide : 3 ≠ 1) hirr
  · simpa [P, Cubic.discr] using hr

/-- Over a field where a depressed cubic with square discriminant always has a root,
there are no normal cubic extensions. -/
theorem not_normal_of_square_discriminant_root {K E : Type*}
    [Field K] [Field E] [Algebra K E] [CharZero K] (hd : finrank K E = 3)
    (root : ∀ p q r : K, (p ≠ 0 ∨ q ≠ 0) → r ^ 2 = -4 * p ^ 3 - 27 * q ^ 2 →
      ∃ x : K, x ^ 3 + p * x + q = 0) :
    ¬ Normal K E := by
  intro hN
  let : Normal K E := hN
  obtain ⟨p, q, r, hI, hpq, hr⟩ := exists_depressed_cubic_of_normal hd
  obtain ⟨x, hx⟩ := root p q r hpq hr
  have hroot : (X ^ 3 + C p * X + C q).IsRoot x := by simpa [Polynomial.IsRoot] using hx
  have hone := Polynomial.degree_eq_one_of_irreducible_of_root hI hroot
  have hthree : (X ^ 3 + C p * X + C q).degree = 3 := by
    simpa using (Polynomial.degree_cubic (a := (1 : K)) (b := (0 : K)) (c := p) (d := q) one_ne_zero)
  rw [hthree] at hone
  exact (by decide : (3 : WithBot ℕ) ≠ 1) hone

end PointlessCubic

namespace PointlessCubic
open Polynomial

/-- The reduced equation in the Hensel step always has a simple real root. -/
theorem simple_residue_root (a : ℝ) :
    ∃ y : ℝ, a * y ^ 3 + y + 1 = 0 ∧ 3 * a * y ^ 2 + 1 ≠ 0 := by
  by_cases ha : a = 0
  · exact ⟨-1, by simp [ha], by simp [ha]⟩
  let f := fun x : ℝ => a*x^3+x+1
  have hc : Continuous f := by fun_prop
  have root : ∃ r : ℝ, f r = 0 := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · let M := max 2 (2 / (-a))
      have hM : 2 ≤ M := le_max_left _ _
      have haM : 2 ≤ (-a)*M := by
        rw [mul_comm]
        exact (div_le_iff₀ (by linarith : 0 < -a)).mp (le_max_right _ _)
      have hs := mul_le_mul_of_nonneg_right haM (sq_nonneg M)
      have h1 : f M ≤ 0 := by dsimp [f]; nlinarith [sq_nonneg (M-1)]
      obtain ⟨r, _, h⟩ := intermediate_value_Icc' (show 0 ≤ M by linarith) hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f M) (f 0) from ⟨h1, by simp [f]⟩)
      exact ⟨r, h⟩
    · obtain ⟨r, _, h⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f (-1)) (f 0) from ⟨by dsimp [f]; linarith, by simp [f]⟩)
      exact ⟨r, h⟩
  obtain ⟨r, eq⟩ := root
  change a*r^3+r+1=0 at eq
  by_cases hd : 3 * a * r ^ 2 + 1 = 0
  · exact ⟨-2*r, by linear_combination eq - 3*r*hd, by intro h; nlinarith⟩
  · exact ⟨r, eq, hd⟩
end PointlessCubic

namespace PointlessCubic

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

open Polynomial


/-- Hensel lift of a simple real root of `aY³+Y+1`, using the monic reciprocal. -/
theorem lifted_rescaled_cubic (a : PowerSeries R) (y : R)
    (root : a.constantCoeff * y ^ 3 + y + 1 = 0) (simple : 3 * a.constantCoeff * y ^ 2 + 1 ≠ 0) :
    ∃ Y : PowerSeries R, a * Y ^ 3 + Y + 1 = 0 := by
  have hy : y ≠ 0 := by rintro rfl; norm_num at root
  have invroot : y⁻¹ ^ 3 + y⁻¹ ^ 2 + a.constantCoeff = 0 := by field_simp; linear_combination root
  have invsimple : 3 * y⁻¹ ^ 2 + 2 * y⁻¹ ≠ 0 := by
    intro hz
    field_simp at hz
    apply simple
    apply (mul_eq_zero.mp (show (3 * a.constantCoeff * y ^ 2 + 1) * y = 0 by
      linear_combination 3 * root - hz)).resolve_right hy
  let g : Polynomial (PowerSeries R) := X ^ 3 + X ^ 2 + C a
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  let u₀ : PowerSeries R := PowerSeries.C y⁻¹
  have monic : g.Monic := by dsimp [g]; monicity!
  have hg : g.eval u₀ ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simpa [g, u₀] using invroot
  have du : IsUnit (g.derivative.eval u₀) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have two : PowerSeries.constantCoeff (2 : PowerSeries R) = 2 := by
      rw [show (2 : PowerSeries R) = 1 + 1 by norm_num, map_add, map_one]; norm_num
    convert invsimple using 1
    simp [g, u₀, two]
    ring
  obtain ⟨u, hu, hm⟩ := HenselianRing.is_henselian (I := I) g monic u₀ hg (du.map (Ideal.Quotient.mk I))
  have hres : u.constantCoeff = y⁻¹ := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hm
    simpa [u₀, sub_eq_zero] using hm
  have unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (hres ▸ inv_ne_zero hy))
  obtain ⟨w, rfl⟩ := unit
  have eq : (w : PowerSeries R) ^ 3 + w ^ 2 + a = 0 := by simpa [g, Polynomial.IsRoot] using hu
  refine ⟨↑(w⁻¹), ?_⟩
  have identity := congrArg (fun z : PowerSeries R => z * (↑w⁻¹ : PowerSeries R) ^ 3) eq
  simp only [add_mul, zero_mul] at identity
  have h1 : (w : PowerSeries R) ^ 3 * (↑w⁻¹ : PowerSeries R) ^ 3 = 1 := by rw [← mul_pow]; simp
  have h2 : (w : PowerSeries R) ^ 2 * (↑w⁻¹ : PowerSeries R) ^ 3 = ↑w⁻¹ := by
    rw [pow_succ (↑w⁻¹ : PowerSeries R) 2, ← mul_assoc, ← mul_pow]; simp
  rw [h1, h2] at identity
  linear_combination identity



open HahnSeries

private theorem square_neq_neg_unit (b w : LaurentSeries R) (hb : b = 0 ∨ 0 < b.order) :
    w^2 ≠ -(4*b+27) := by
  intro h
  have h₄ : (4 : LaurentSeries R) = single (0 : ℤ) (4 : R) := rfl
  have h₂₇ : (27 : LaurentSeries R) = single (0 : ℤ) (27 : R) := rfl
  have small : (27 : LaurentSeries R).orderTop < (4*b).orderTop := by
    by_cases h0 : b = 0
    · simp [h0, h₂₇, HahnSeries.orderTop_single (by norm_num : (27 : R) ≠ 0)]
    · have hp := hb.resolve_left h0
      rw [h₂₇, orderTop_single (by norm_num : (27 : R) ≠ 0), orderTop_mul,
        h₄, orderTop_single (by norm_num : (4 : R) ≠ 0),
        ← order_eq_orderTop_of_ne_zero h0, ← WithTop.coe_add, WithTop.coe_lt_coe]
      omega
  have hl := congrArg HahnSeries.leadingCoeff h
  rw [pow_two, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_add_eq_right small,
    h₂₇, leadingCoeff_of_single] at hl
  nlinarith [sq_nonneg w.leadingCoeff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem powerSeries_of_nonnegative_order (x : LaurentSeries R) (h : 0 ≤ x.order) :
    ∃ a : PowerSeries R, HahnSeries.ofPowerSeries ℤ R a = x := by
  refine ⟨PowerSeries.X ^ x.order.toNat * x.powerSeriesPart, ?_⟩
  exact LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)

/-- If Hensel lifting solves aY³+Y+1 over the power series ring, each depressed
cubic with square discriminant has a root over its Laurent series field. -/
theorem residue_depressed_root_of_square
    (lift : ∀ a : PowerSeries R, ∃ y : PowerSeries R, a*y^3+y+1=0)
    (p q w : LaurentSeries R) (hs : w^2 = -4*p^3-27*q^2) :
    ∃ x : LaurentSeries R, x^3+p*x+q=0 := by
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  let b := p^3/q^2
  have hs' : (w/q)^2 = -(4*b+27) := by
    dsimp [b]; field_simp; linear_combination hs
  by_cases hp : p = 0
  · exact (square_neq_neg_unit b (w/q) (Or.inl (by simp [b,hp])) hs').elim
  let a := q^2/p^3
  have hab : a*b=1 := by dsimp [a,b]; field_simp
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hord := congrArg HahnSeries.order hab
  rw [order_mul ha hb, order_one] at hord
  have hn : 0 ≤ a.order := by
    by_contra! h
    exact square_neq_neg_unit b (w/q) (Or.inr (by omega)) hs'
  obtain ⟨a', heq⟩ := powerSeries_of_nonnegative_order a hn
  obtain ⟨y, hy⟩ := lift a'
  let Y := ofPowerSeries ℤ R y
  have hy' := congrArg (ofPowerSeries ℤ R) hy
  simp only [map_add, map_mul, map_pow, map_one, map_zero, heq] at hy'
  change a*Y^3+Y+1=0 at hy'
  refine ⟨q/p * Y, ?_⟩
  dsimp [a] at hy'
  field_simp at hy' ⊢
  linear_combination q*hy'

end

/-- A depressed cubic with square discriminant has a Laurent-series root in any universe. -/
theorem lifted_depressed_root_of_square.{u} (p q w : LaurentSeries (ULift.{u} ℝ))
    (h : w ^ 2 = -4 * p ^ 3 - 27 * q ^ 2) :
    ∃ x : LaurentSeries (ULift.{u} ℝ), x ^ 3 + p * x + q = 0 := by
  let : IsStrictOrderedRing (ULift.{u} ℝ) := Function.Injective.isStrictOrderedRing
    ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) .rfl .rfl
  apply residue_depressed_root_of_square _ p q w h
  intro a
  obtain ⟨y, hr, hs⟩ := simple_residue_root a.constantCoeff.down
  exact lifted_rescaled_cubic a (ULift.up y) (ULift.down_injective hr)
    (fun hz => hs (congrArg ULift.down hz))

end PointlessCubic

private theorem realLaurentSeriesCounterexample.{v} : ¬ (type_of% @OMA.S_mo_369132.main.{v}) := by
  let R := ULift.{v} ℝ
  let K := LaurentSeries R
  let : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap R K).injective
  obtain ⟨a, ha⟩ := OMA.S_mo_369132.exists_real_cube_root_neg_two.{v}
  apply OMA.S_mo_369132.disproof_of_no_normal_extension R a ha
  intro E hd
  apply PointlessCubic.not_normal_of_square_discriminant_root hd
  intro p q r _ h
  exact PointlessCubic.lifted_depressed_root_of_square p q r h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369132.main) :=
  realLaurentSeriesCounterexample
