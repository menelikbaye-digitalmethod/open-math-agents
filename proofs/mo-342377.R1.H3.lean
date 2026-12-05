import OMAReductions.R_mo_342377_R1

-- Step mo-342377.R1.H3: hypothesis H3 of reduction mo-342377.R1
-- Credit: @apullin

/-!
For a point on the cubic, three square roots give a monic quartic whose
discriminant is fixed. Hermite finiteness puts the roots in a common
number field. Ratios of complementary pair sums then give algebraic
units, after fixing a residue class. The real logarithms have rank at
most two because two of the sums are complex conjugate. Their local
2-adic logarithms therefore satisfy a linear relation, which cannot
hold on an accumulating set: successive derivatives give a
Vandermonde system in three distinct squares.

The use of a local logarithm follows the principle of Skolem's method;
see Tzanakis, On the application of Skolem's p-adic method to the
solution of Thue equations, doi:10.1016/0022-314X(88)90098-4.
-/

-- The quartic attached to a solution and its discriminant.
section

open Polynomial
open scoped ComplexConjugate

noncomputable section
namespace PochhammerH3

def quartic (x z : ℤ) : ℤ[X] :=
  X ^ 4 - C (6 * x) * X ^ 2 - C (4 * z) * X + C (4 - 3 * x ^ 2)

def cubicRoots (u v : ℝ) : Fin 3 → ℂ :=
  ![(u : ℂ), -(u : ℂ) / 2 + (v : ℂ) * Complex.I,
    -(u : ℂ) / 2 - (v : ℂ) * Complex.I]

theorem exists_cubic_parameters : ∃ u v : ℝ,
    6 < u ∧ v > 0 ∧ u ^ 3 - 16 * u = 144 ∧ 4 * v ^ 2 = 3 * u ^ 2 - 64 := by
  let f : ℝ → ℝ := fun u => u ^ 3 - 16 * u
  have hf : Continuous f := by fun_prop
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show (6 : ℝ) ≤ 7 by norm_num)
    hf.continuousOn (show (144 : ℝ) ∈ Set.Icc (f 6) (f 7) by norm_num [f])
  have hu' : 6 < u := by
    refine lt_of_le_of_ne hu.1 ?_
    rintro rfl
    norm_num [f] at he
  have h : 0 < 3 * u ^ 2 - 64 := by nlinarith [sq_nonneg (u - 6)]
  refine ⟨u, Real.sqrt (3 * u ^ 2 - 64) / 2, hu', by positivity, he, ?_⟩
  nlinarith [Real.sq_sqrt h.le]

theorem cubicRoots_injective (u v : ℝ) (hv : 0 < v) :
    Function.Injective (cubicRoots u v) := by
  intro i j h
  have he := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> simp [cubicRoots] at he ⊢ <;> linarith

theorem cubicRoots_sym (u v : ℝ) (hu : u ^ 3 - 16 * u = 144)
    (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64) :
    let r := cubicRoots u v
    r 0 + r 1 + r 2 = 0 ∧
    r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -16 ∧
    r 0 * r 1 * r 2 = 144 := by
  have hu' := congrArg (fun x : ℝ => (x : ℂ)) hu
  have hv' := congrArg (fun x : ℝ => (x : ℂ)) hv
  push_cast at hu' hv'
  dsimp [cubicRoots]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination hv' / 4 - (v : ℂ) ^ 2 * Complex.I_sq
  · linear_combination hu' + (u : ℂ) * hv' / 4 -
      (u : ℂ) * (v : ℂ) ^ 2 * Complex.I_sq

def quarticRoots {K : Type*} [Field K] (s : Fin 3 → K) : Fin 4 → K :=
  ![(s 0 + s 1 + s 2) / 2, (s 0 - s 1 - s 2) / 2,
    (-s 0 + s 1 - s 2) / 2, (-s 0 - s 1 + s 2) / 2]

theorem quarticRoots_prod {K : Type*} [Field K] [CharZero K] (s : Fin 3 → K) (w : K) :
    (∏ i : Fin 4, (w - quarticRoots s i)) =
      w ^ 4 - (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) / 2 * w ^ 2 -
      s 0 * s 1 * s 2 * w +
      ((s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) ^ 2 -
        4 * (s 0 ^ 2 * s 1 ^ 2 + s 0 ^ 2 * s 2 ^ 2 + s 1 ^ 2 * s 2 ^ 2)) / 16 := by
  simp [quarticRoots, Fin.prod_univ_succ]
  ring

theorem quarticRoots_discr {K : Type*} [Field K] [CharZero K] (s : Fin 3 → K) :
    ((quarticRoots s 0 - quarticRoots s 1) * (quarticRoots s 0 - quarticRoots s 2) *
      (quarticRoots s 0 - quarticRoots s 3) * (quarticRoots s 1 - quarticRoots s 2) *
      (quarticRoots s 1 - quarticRoots s 3) * (quarticRoots s 2 - quarticRoots s 3)) ^ 2 =
    ((s 0 ^ 2 - s 1 ^ 2) * (s 0 ^ 2 - s 2 ^ 2) * (s 1 ^ 2 - s 2 ^ 2)) ^ 2 := by
  simp [quarticRoots]
  ring

theorem cubic_discr_identity {K : Type*} [CommRing K] (r s t : K) :
    ((r - s) * (r - t) * (s - t)) ^ 2 =
      (r + s + t) ^ 2 * (r*s + r*t + s*t) ^ 2 - 4 * (r*s + r*t + s*t) ^ 3 -
      4 * (r + s + t) ^ 3 * (r*s*t) - 27 * (r*s*t) ^ 2 +
      18 * (r + s + t) * (r*s + r*t + s*t) * (r*s*t) := by
  ring

theorem cubicRoots_discr (u v : ℝ) (hu : u ^ 3 - 16 * u = 144)
    (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64) :
    let r := cubicRoots u v
    ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = -543488 := by
  let r := cubicRoots u v
  change ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = -543488
  obtain ⟨h₀, h₁, h₂⟩ := cubicRoots_sym u v hu hv
  rw [cubic_discr_identity, h₀, h₁, h₂]
  norm_num

theorem exists_square_roots (u v : ℝ) (x : ℤ) (hu : 0 < 4 * (x : ℝ) + u) :
    ∃ s : Fin 3 → ℂ, (∀ i, s i ^ 2 = 4 * (x : ℂ) + cubicRoots u v i) ∧
      s 0 = (Real.sqrt (4 * (x : ℝ) + u) : ℝ) ∧ s 2 = conj (s 1) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (4 * (x : ℂ) + cubicRoots u v 1)
    (show 0 < 2 by decide)
  refine ⟨![(Real.sqrt (4 * (x : ℝ) + u) : ℂ), w, conj w], ?_, rfl, rfl⟩
  intro i
  fin_cases i
  · simpa [cubicRoots] using congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt hu.le)
  · exact hw
  · have h := congrArg (conj : ℂ →+* ℂ) hw
    simp [cubicRoots, map_ofNat, sub_eq_add_neg] at h ⊢
    exact h

theorem square_root_prod_sq (x : ℤ) (u v : ℝ) (hu : u ^ 3 - 16 * u = 144)
    (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64) (s : Fin 3 → ℂ)
    (hs : ∀ i, s i ^ 2 = 4 * (x : ℂ) + cubicRoots u v i) :
    (s 0 * s 1 * s 2) ^ 2 = 16 * (4 * (x : ℂ) ^ 3 - 4 * (x : ℂ) + 9) := by
  let r := cubicRoots u v
  obtain ⟨h₀, h₁, h₂⟩ := cubicRoots_sym u v hu hv
  rw [mul_pow, mul_pow, hs, hs, hs]
  linear_combination 16 * (x : ℂ) ^ 2 * h₀ + 4 * (x : ℂ) * h₁ + h₂

theorem quartic_factor (x z : ℤ) (u v : ℝ) (hu : u ^ 3 - 16 * u = 144)
    (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64) (s : Fin 3 → ℂ)
    (hs : ∀ i, s i ^ 2 = 4 * (x : ℂ) + cubicRoots u v i)
    (hp : s 0 * s 1 * s 2 = 4 * (z : ℂ)) :
    (quartic x z).map (Int.castRingHom ℂ) =
      ∏ i : Fin 4, (X - C (quarticRoots s i)) := by
  let r := cubicRoots u v
  obtain ⟨h₀, h₁, _⟩ := cubicRoots_sym u v hu hv
  have ha : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 12 * (x : ℂ) := by
    rw [hs, hs, hs]
    linear_combination h₀
  have hb : s 0 ^ 2 * s 1 ^ 2 + s 0 ^ 2 * s 2 ^ 2 + s 1 ^ 2 * s 2 ^ 2 =
      48 * (x : ℂ) ^ 2 - 16 := by
    rw [hs, hs, hs]
    linear_combination h₁ + 8 * (x : ℂ) * h₀
  apply Polynomial.funext
  intro w
  simp only [quartic, eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_ofNat, map_mul, map_sub, map_pow, Int.coe_castRingHom, eval_prod, eval_sub, eval_X, eval_C]
  simp only [eval₂_ofNat]
  rw [quarticRoots_prod, ha, hb, hp]
  ring

theorem quartic_monic (x z : ℤ) : (quartic x z).Monic := by
  unfold quartic
  monicity <;> norm_num

theorem quarticRoots_int (x z : ℤ) (s : Fin 3 → ℂ)
    (h : (quartic x z).map (Int.castRingHom ℂ) =
      ∏ i : Fin 4, (X - C (quarticRoots s i))) (i : Fin 4) :
    IsIntegral ℤ (quarticRoots s i) := by
  refine ⟨quartic x z, quartic_monic x z, ?_⟩
  change eval₂ (Int.castRingHom ℂ) (quarticRoots s i) (quartic x z) = 0
  rw [← eval_map, h, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end PochhammerH3

end
end

-- Integral roots and the uniform bound on the root fields.
section

open Set Finset Module Polynomial IntermediateField
open scoped NumberField

noncomputable section
namespace PochhammerH3

theorem integralBasis_det_factor (K : Type*) [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ m : ℤ, Algebra.discr ℚ b = ((m ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
  let b' := (NumberField.integralBasis K).reindex ((NumberField.integralBasis K).indexEquiv b)
  have hm (i j : ι) : IsIntegral ℤ (b'.toMatrix b i j) := by
    let x : 𝓞 K := ⟨b j, hb j⟩
    change IsIntegral ℤ (b'.repr (b j) i)
    simp only [b', Basis.repr_reindex_apply]
    change IsIntegral ℤ ((NumberField.integralBasis K).repr
      (algebraMap (𝓞 K) K x) _)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hm)
  refine ⟨m, ?_⟩
  rw [← b'.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul, ← hm]
  simp [b', NumberField.coe_discr, Algebra.discr_reindex]

def offDiag (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ≠ p.2

theorem discr_ordered {F : Type*} [Field F] (f : Fin n → F) :
    ∏ p ∈ offDiag n, (f p.2 - f p.1) ^ 2 =
      (∏ i : Fin n, ∏ j ∈ Ioi i, (f j - f i) ^ 2) ^ 2 := by
  classical
  let S := univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let T := univ.filter fun p : Fin n × Fin n => p.2 < p.1
  let g : Fin n × Fin n → F := fun p => (f p.2 - f p.1) ^ 2
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hp ht
    exact (not_lt_of_gt ((Finset.mem_filter.mp hp).2)) (Finset.mem_filter.mp ht).2
  have hST' : S ∪ T = offDiag n := by
    ext ⟨i,j⟩
    simp only [S, T, offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hswap : ∏ p ∈ T, g p = ∏ p ∈ S, g p := by
    refine Finset.prod_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · simp [S, T]
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simpa [Prod.mk.injEq, and_comm] using h
    · intro p hp
      exact ⟨p.swap, by simpa [S, T] using hp, Prod.swap_swap p⟩
    · intro p _
      dsimp [g]
      ring
  have hS : (∏ p ∈ S, g p) = ∏ i : Fin n, ∏ j ∈ Ioi i, g (i,j) := by
    classical
    rw [← Finset.prod_sigma (f := fun p : Σ _ : Fin n, Fin n => g (p.1, p.2))]
    refine Finset.prod_bij (fun p hp => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · simp [S]
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ e
      cases e
      rfl
    · rintro ⟨i,j⟩ h
      exact ⟨(i,j), by simpa [S] using h, rfl⟩
    · simp
  change ∏ p ∈ offDiag n, g p = _
  rw [← hST', Finset.prod_union hST, hswap, hS, pow_two]

theorem finite_field_of_bounded_discr (A : Type*) [Field A] [CharZero A] (N : ℕ) :
    ∃ L : IntermediateField ℚ A, FiniteDimensional ℚ L ∧
      ∀ K : IntermediateField ℚ A, ∀ hK : FiniteDimensional ℚ K,
        haveI : FiniteDimensional ℚ K := hK
        letI : NumberField K := ⟨⟩
        |NumberField.discr K| ≤ (N : ℤ) → K ≤ L := by
  classical
  let S := {K : { F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
    haveI : FiniteDimensional ℚ K := K.prop
    letI : NumberField K := ⟨⟩
    |NumberField.discr K| ≤ (N : ℤ)}
  have hS : S.Finite := NumberField.finite_of_discr_bdd A N
  haveI : Finite S := hS.to_subtype
  let f : S → IntermediateField ℚ A := fun K => K.1.1
  haveI (K : S) : FiniteDimensional ℚ (f K) := K.1.2
  refine ⟨⨆ K, f K, inferInstance, ?_⟩
  intro K hK h
  exact le_iSup f ⟨⟨K,hK⟩,h⟩

open scoped IntermediateField in
theorem discr_adjoin_bound {f : ℤ[X]} {r : Fin 4 → ℂ}
    (hf : f.map (Int.castRingHom ℂ) = ∏ i : Fin 4, (X - C (r i)))
    (hint : ∀ i, IsIntegral ℤ (r i))
    (D : ℤ) (hD : D ≠ 0)
    (hd : (∏ p ∈ offDiag 4, (r p.2 - r p.1) ^ 2) = (D : ℂ) ^ 2)
    (i : Fin 4) :
    let K := ℚ⟮r i⟯
    haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
      ((hint i).tower_top (A := ℚ))
    letI : NumberField K := ⟨⟩
    |NumberField.discr K| ≤ D ^ 2 := by
  classical
  let K := ℚ⟮r i⟯
  let hI : IsIntegral ℚ (r i) := (hint i).tower_top
  let pb := IntermediateField.adjoin.powerBasis hI
  haveI : FiniteDimensional ℚ K := pb.finite
  haveI : NumberField K := ⟨⟩
  change |NumberField.discr K| ≤ D ^ 2
  have hg : (pb.gen : ℂ) = r i := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hgin : IsIntegral ℤ pb.gen :=
    (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp (by simpa [hg] using hint i)
  obtain ⟨m, hm⟩ := integralBasis_det_factor K pb.basis (fun j => by
    rw [PowerBasis.basis_eq_pow]
    exact hgin.pow _)
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  have hroot (j : Fin pb.dim) : ∃ k, e j pb.gen = r k := by
    have hh : aeval pb.gen f = 0 := by
      apply (algebraMap K ℂ).injective
      change (IsScalarTower.toAlgHom ℤ K ℂ) (aeval pb.gen f) =
        (IsScalarTower.toAlgHom ℤ K ℂ) 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ K ℂ)]
      change eval₂ (Int.castRingHom ℂ) (pb.gen : ℂ) f = 0
      rw [hg, ← eval_map, hf, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hh' : eval₂ (Int.castRingHom ℂ) (e j pb.gen) f = 0 := by
      have := congrArg (e j) hh
      change ((e j).restrictScalars ℤ) (aeval pb.gen f) = ((e j).restrictScalars ℤ) 0 at this
      rw [map_zero, ← Polynomial.aeval_algHom_apply ((e j).restrictScalars ℤ)] at this
      exact this
    rw [← eval_map, hf, eval_prod, Finset.prod_eq_zero_iff] at hh'
    obtain ⟨k, _, hk⟩ := hh'
    exact ⟨k, sub_eq_zero.mp (by simpa using hk)⟩
  choose a ha using hroot
  have hai : Function.Injective a := by
    intro j k he
    apply e.injective
    apply pb.algHom_ext
    exact (ha j).trans ((congrArg r he).trans (ha k).symm)
  let a₂ : Fin pb.dim × Fin pb.dim ↪ Fin 4 × Fin 4 :=
    Function.Embedding.prodMap ⟨a, hai⟩ ⟨a, hai⟩
  let S := (offDiag pb.dim).map a₂
  have hS : S ⊆ offDiag 4 := by
    intro p hp
    obtain ⟨⟨j,k⟩,hjk,rfl⟩ := Finset.mem_map.mp hp
    simpa [offDiag, a₂, hai.eq_iff] using hjk
  let g : Fin 4 × Fin 4 → ℂ := fun p => (r p.2 - r p.1) ^ 2
  have hdS : (∏ p ∈ S, g p) = (algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)) ^ 2 := by
    rw [Finset.prod_map]
    change (∏ p ∈ offDiag pb.dim, (r (a p.2) - r (a p.1)) ^ 2) = _
    simp_rw [← ha]
    rw [discr_ordered (fun j => e j pb.gen)]
    exact congrArg (fun v : ℂ => v ^ 2) (Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e).symm
  let c := ∏ p ∈ offDiag 4 \ S, g p
  have hc : IsIntegral ℤ c := IsIntegral.prod _ fun p _ => ((hint p.2).sub (hint p.1)).pow 2
  have hcd : (D : ℂ) ^ 2 = ((NumberField.discr K : ℤ) : ℂ) *
      (c * (((m ^ 4 * NumberField.discr K : ℤ) : ℂ))) := by
    rw [← hd, ← Finset.prod_sdiff hS (f := g), hdS, hm]
    simp only [c, Int.cast_mul, Int.cast_pow, map_mul, map_pow, map_intCast]
    ring
  have hn : (NumberField.discr K : ℚ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  have hiq : IsIntegral ℤ ((D : ℚ) ^ 2 / (NumberField.discr K : ℚ)) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    have hcan : ((NumberField.discr K : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn
    have he := (div_eq_iff hcan).mpr (hcd.trans (mul_comm _ _))
    simp only [map_div₀, map_pow, map_intCast]
    rw [he]
    exact hc.mul isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hiq
  have he : D ^ 2 = (NumberField.discr K) * q := by
    have h' := (div_eq_iff hn).mp hq.symm
    rw [mul_comm] at h'
    change (D : ℚ) ^ 2 = (NumberField.discr K : ℚ) * (q : ℚ) at h'
    exact_mod_cast h'
  have hdiv : (NumberField.discr K).natAbs ∣ (D ^ 2).natAbs :=
    Int.natAbs_dvd_natAbs.mpr ⟨q, he⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (pow_ne_zero _ hD)) hdiv
  simpa [Int.natAbs_of_nonneg (sq_nonneg D), Int.natCast_natAbs] using
    (show ((NumberField.discr K).natAbs : ℤ) ≤ ((D ^ 2).natAbs : ℤ) by exact_mod_cast hle)

end PochhammerH3

end
end

-- A single number field containing all three square roots.
section

open Polynomial Set
open scoped IntermediateField NumberField ComplexConjugate

noncomputable section
namespace PochhammerH3

def curveX : Set ℤ := {x | 3 ≤ x ∧ ∃ z : ℤ, z ^ 2 = 4 * x ^ 3 - 4 * x + 9}

theorem cubic_prod_of_sym {F : Type*} [CommRing F] (r : Fin 3 → F)
    (h₀ : r 0 + r 1 + r 2 = 0)
    (h₁ : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = -16)
    (h₂ : r 0 * r 1 * r 2 = 144) (w : F) :
    (∏ i, (w - r i)) = w ^ 3 - 16 * w - 144 := by
  rw [Fin.prod_univ_three]
  linear_combination -w ^ 2 * h₀ + w * h₁ - h₂

theorem quartic_ordered_discr (s : Fin 3 → ℂ) (x : ℤ) (u v : ℝ)
    (hu : u ^ 3 - 16 * u = 144) (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64)
    (hs : ∀ i, s i ^ 2 = 4 * (x : ℂ) + cubicRoots u v i) :
    (∏ p ∈ offDiag 4, (quarticRoots s p.2 - quarticRoots s p.1) ^ 2) =
      ((-543488 : ℤ) : ℂ) ^ 2 := by
  let q := quarticRoots s
  rw [discr_ordered]
  have h₀ : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h : (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (q j - q i) ^ 2) =
      ((q 0 - q 1) * (q 0 - q 2) * (q 0 - q 3) * (q 1 - q 2) *
        (q 1 - q 3) * (q 2 - q 3)) ^ 2 := by
    simp [Fin.prod_univ_succ, h₀]
    ring
  change (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (q j - q i) ^ 2) ^ 2 = _
  rw [h, quarticRoots_discr, hs, hs, hs]
  simp only [add_sub_add_left_eq_sub]
  norm_num [cubicRoots_discr u v hu hv]

theorem squareRoots_in_common_field (u v : ℝ) (hu₀ : 6 < u)
    (_hv₀ : 0 < v) (hu : u ^ 3 - 16 * u = 144) (hv : 4 * v ^ 2 = 3 * u ^ 2 - 64) :
    ∃ (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧
      ∃ s : curveX → Fin 3 → K,
        (∀ (x : curveX) i, IsIntegral ℤ (s x i)) ∧
        (∀ (x : curveX) i, ((s x i : K) : ℂ) ^ 2 = 4 * (x.1 : ℂ) + cubicRoots u v i) ∧
        (∀ x : curveX, conj ((s x 0 : K) : ℂ) = ((s x 0 : K) : ℂ) ∧
          conj ((s x 1 : K) : ℂ) = ((s x 2 : K) : ℂ)) := by
  classical
  obtain ⟨K, hK, hcontain⟩ := finite_field_of_bounded_discr ℂ (543488 ^ 2)
  have hR (x : curveX) := exists_square_roots u v x.1
    (show 0 < 4 * (x.1 : ℝ) + u by
      have hx : (3 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast x.2.1
      linarith)
  choose s hs hs₀ hs₂ using hR
  have hq (x : curveX) : ∃ z' : ℤ, s x 0 * s x 1 * s x 2 = 4 * (z' : ℂ) := by
    obtain ⟨z,hz⟩ := x.2.2
    have hz' := congrArg (fun k : ℤ => (k : ℂ)) hz
    push_cast at hz'
    have H := square_root_prod_sq x.1 u v hu hv (s x) (hs x)
    rw [← hz'] at H
    have eqsq : (s x 0 * s x 1 * s x 2) ^ 2 = (4 * (z : ℂ)) ^ 2 := by
      linear_combination H
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqsq with e | e
    · exact ⟨z, e⟩
    · exact ⟨-z, by push_cast; linear_combination e⟩
  choose z hsz using hq
  have hfactor (x : curveX) := quartic_factor x.1 (z x) u v hu hv (s x) (hs x) (hsz x)
  have hInt (x : curveX) := quarticRoots_int x.1 (z x) (s x) (hfactor x)
  have hKq (x : curveX) (i : Fin 4) : quarticRoots (s x) i ∈ K := by
    have h :=
      discr_adjoin_bound (hfactor x) (hInt x) (-543488) (by norm_num)
        (quartic_ordered_discr (s x) x.1 u v hu hv (hs x)) i
    let K' := ℚ⟮quarticRoots (s x) i⟯
    have hF : FiniteDimensional ℚ K' := IntermediateField.adjoin.finiteDimensional
      ((hInt x i).tower_top (A := ℚ))
    apply hcontain K' hF (by norm_num at h ⊢; exact h)
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hsq_sum (x : curveX) (i : Fin 3) :
      s x i = quarticRoots (s x) 0 + quarticRoots (s x) i.succ := by
    fin_cases i <;> simp [quarticRoots] <;> ring
  have hsk (x : curveX) (i : Fin 3) : s x i ∈ K := by
    rw [hsq_sum]
    exact K.add_mem (hKq x 0) (hKq x i.succ)
  refine ⟨K, hK, fun x i => ⟨s x i, hsk x i⟩, ?_, hs, ?_⟩
  · intro x i
    apply (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp
    change IsIntegral ℤ (s x i)
    rw [hsq_sum]
    exact (hInt x 0).add (hInt x i.succ)
  · intro x
    change conj (s x 0) = s x 0 ∧ conj (s x 1) = s x 2
    exact ⟨by simp [hs₀ x], (hs₂ x).symm⟩

end PochhammerH3

end
end

-- The local 2-adic logarithm.
section

open Filter Metric NormedSpace
open scoped Topology NNReal

noncomputable section
namespace PochhammerH3

section Log
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem norm_eq_one_of_sub_lt_one {x : F} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h₁ := IsUltrametricDist.norm_add_le_max (x - 1) 1
  have h₂ := IsUltrametricDist.norm_add_le_max (1 - x) x
  rw [sub_add_cancel, norm_one, max_eq_right hx.le] at h₁
  rw [sub_add_cancel, norm_one, norm_sub_rev 1 x] at h₂
  exact le_antisymm h₁ (le_of_not_gt fun h =>
    (not_lt_of_ge h₂) (max_lt hx h))

theorem principal_mul {x y : F} {e : ℝ} (he : e ≤ 1)
    (hx : ‖x - 1‖ < e) (hy : ‖y - 1‖ < e) : ‖x * y - 1‖ < e := by
  have hx₁ := norm_eq_one_of_sub_lt_one (hx.trans_le he)
  rw [show x * y - 1 = (x - 1) + x * (y - 1) by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_mul, hx₁, one_mul]
  exact max_lt hx hy

theorem principal_inv {x : F} {e : ℝ} (he : e ≤ 1) (hx : ‖x - 1‖ < e) :
    ‖x⁻¹ - 1‖ < e := by
  have hx₁ := norm_eq_one_of_sub_lt_one (hx.trans_le he)
  have hx₀ : x ≠ 0 := by intro H; simp [H] at hx₁
  rw [show x⁻¹ - 1 = (1 - x) * x⁻¹ by field_simp, norm_mul, norm_inv, hx₁,
    inv_one, mul_one, norm_sub_rev]
  exact hx

variable [CompleteSpace F] [CharZero F]

theorem exists_local_log (hR : 0 < (expSeries F F).radius) :
    ∃ (e : ℝ) (L : F → F), 0 < e ∧ e ≤ 1 ∧ L 1 = 0 ∧
      (∀ x, ‖x - 1‖ < e → AnalyticAt F L x ∧ HasDerivAt L x⁻¹ x) ∧
      (∀ x y, ‖x - 1‖ < e → ‖y - 1‖ < e → L (x * y) = L x + L y) := by
  let expF : F → F := exp
  have hf : AnalyticAt F expF 0 :=
    (hasFPowerSeriesAt_exp_zero_of_radius_pos hR).analyticAt
  have hf' : deriv expF 0 = 1 := (hasDerivAt_exp_zero_of_radius_pos hR).deriv
  have hf₀ : expF 0 = 1 := exp_zero
  have hd : deriv expF 0 ≠ 0 := by simp [hf']
  let L := hf.hasStrictDerivAt.localInverse expF (deriv expF 0) 0 hd
  have hleft : ∀ᶠ x in 𝓝 (0 : F), L (expF x) = x :=
    hf.hasStrictDerivAt.eventually_left_inverse hd
  have hright : ∀ᶠ y in 𝓝 (1 : F), expF (L y) = y := by
    rw [← hf₀]
    exact hf.hasStrictDerivAt.eventually_right_inverse hd
  have hL₀ : L 1 = 0 := by simpa only [hf₀] using hleft.self_of_nhds
  have hLa : AnalyticAt F L 1 := by
    rw [← hf₀]
    exact hf.analyticAt_localInverse hd
  obtain ⟨d, hd₀, hd'⟩ := Metric.eventually_nhds_iff.mp (hleft.and
    (Metric.eball_mem_nhds (0 : F) hR))
  have hd'' (x : F) (hx : ‖x‖ < d) :=
    hd' (by simpa [dist_eq_norm] using hx : dist x 0 < d)
  have hLn : ∀ᶠ x in 𝓝 (1 : F), ‖L x‖ < d := by
    have hv : ∀ᶠ x in 𝓝 (1 : F), L x ∈ Metric.ball (L 1) d :=
      hLa.continuousAt (Metric.ball_mem_nhds (L 1) hd₀)
    simpa [Metric.mem_ball, dist_eq_norm, hL₀] using hv
  obtain ⟨e', he'₀, he'⟩ := Metric.eventually_nhds_iff.mp
    (hright.and (hLa.eventually_analyticAt.and hLn))
  let e := min e' 1
  have he₀ : 0 < e := lt_min he'₀ zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have he (x : F) (hx : ‖x - 1‖ < e) :=
    he' (by simpa [dist_eq_norm] using hx.trans_le (min_le_left e' 1) : dist x 1 < e')
  refine ⟨e, L, he₀, he₁, hL₀, ?_, ?_⟩
  · intro x hx
    obtain ⟨hex, ha, hb⟩ := he x hx
    refine ⟨ha, ?_⟩
    have h₁ : HasDerivAt expF (expF (L x)) (L x) :=
      hasDerivAt_exp_of_mem_ball (hd'' _ hb).2
    have hEq : (fun y => expF (L y)) =ᶠ[𝓝 x] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show x ∈ Metric.ball (1 : F) e by simpa [Metric.mem_ball, dist_eq_norm] using hx)]
        with y hy
      exact (he y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)).1
    have hprod : expF (L x) * deriv L x = 1 :=
      ((hEq.hasDerivAt_iff.mp (h₁.comp x ha.differentiableAt.hasDerivAt))).unique
        (hasDerivAt_id x)
    rw [hex] at hprod
    have hx₀ : x ≠ 0 := by
      have := norm_eq_one_of_sub_lt_one (hx.trans_le he₁)
      intro h
      simp [h] at this
    have hv : deriv L x = x⁻¹ := by
      apply (mul_left_cancel₀ hx₀)
      simpa [hx₀] using hprod
    exact hv ▸ ha.differentiableAt.hasDerivAt
  · intro x y hx hy
    obtain ⟨hex, _, hbx⟩ := he x hx
    obtain ⟨hey, _, hby⟩ := he y hy
    have hab := (IsUltrametricDist.norm_add_le_max (L x) (L y)).trans_lt (max_lt hbx hby)
    have hxy : expF (L x + L y) = x * y := by
      rw [show expF (L x + L y) = expF (L x) * expF (L y) from
        exp_add_of_mem_ball (hd'' _ hbx).2 (hd'' _ hby).2, hex, hey]
    rw [← hxy, (hd'' _ hab).1]

end Log


end PochhammerH3

end
end

-- A discrete group of real logarithms bounds the 2-adic linear span.
section

open Module Set

noncomputable section
namespace PochhammerH3

theorem padic_rank_two {G F : Type*} [AddCommGroup G] [Field F] [CharZero F]
    (A : G →ₗ[ℤ] ℝ × ℝ) (B : G →ₗ[ℤ] (Fin 3 → F))
    (hfin : {g : G | ‖A g‖ ≤ 1}.Finite) :
    ∃ c : Fin 3 → F, c ≠ 0 ∧ ∀ g, ∑ i, c i * B g i = 0 := by
  classical
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro g hg
    rw [LinearMap.mem_ker] at hg ⊢
    have hB (n : ℕ) : n • g ∈ {g : G | ‖A g‖ ≤ 1} := by simp [hg]
    obtain ⟨n, _, m, _, hnm, he⟩ :=
      Set.infinite_univ.exists_ne_map_eq_of_mapsTo (fun n _ => hB n) hfin
    by_contra h
    have he' : n • B g = m • B g := by simpa using congrArg B he
    apply hnm
    have hsm : (n : F) • B g = (m : F) • B g := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact he'
    exact_mod_cast (smul_left_injective F h hsm)
  let R := LinearMap.range A
  haveI : DiscreteTopology R := by
    apply discreteTopology_of_isOpen_singleton_zero
    refine isOpen_singleton_of_finite_mem_nhds 0
      (s := Metric.closedBall (0 : R) 1) (Metric.closedBall_mem_nhds _ zero_lt_one) ?_
    refine (hfin.image A.rangeRestrict).subset ?_
    rintro ⟨x, ⟨g, rfl⟩⟩ hx
    refine ⟨g, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, R] using hx
  have hr : finrank ℤ R ≤ 2 := by
    have h := Real.finrank_eq_int_finrank_of_discrete
      (s := (R : Set (ℝ × ℝ))) (by rw [Submodule.span_eq]; infer_instance)
    rw [Set.finrank, Set.finrank, Submodule.span_eq] at h
    rw [← h]
    exact (Submodule.finrank_le _).trans (by simp)
  let D : R →ₗ[ℤ] (Fin 3 → F) := ((LinearMap.ker A).liftQ B hker).comp
    A.quotKerEquivRange.symm.toLinearMap
  have hD (g : G) : D (A.rangeRestrict g) = B g := by
    change ((LinearMap.ker A).liftQ B hker) (A.quotKerEquivRange.symm (A.rangeRestrict g)) = _
    have he : A.quotKerEquivRange.symm (A.rangeRestrict g) = (LinearMap.ker A).mkQ g := by
      apply A.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [he]
    rfl
  let b := Module.Free.chooseBasis ℤ R
  let W := Submodule.span F (Set.range (D ∘ b))
  have hW : finrank F W ≤ 2 := by
    refine (finrank_span_le_card (R := F) (Set.range (D ∘ b))).trans ?_
    rw [Set.toFinset_card]
    refine (Fintype.card_range_le (D ∘ b)).trans ?_
    simpa only [← Module.finrank_eq_card_chooseBasisIndex] using hr
  have hmem (g : G) : B g ∈ W := by
    rw [← hD g, ← b.sum_repr (A.rangeRestrict g), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem W _ (Submodule.subset_span (Set.mem_range_self i))
  have hWT : W ≠ ⊤ := by
    intro hw
    rw [hw, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hW
    omega
  have hAnn : W.dualAnnihilator ≠ ⊥ := by simpa using hWT
  obtain ⟨ℓ, hℓ, hn⟩ := W.dualAnnihilator.ne_bot_iff.mp hAnn
  let c : Fin 3 → F := fun i => ℓ (Pi.basisFun F (Fin 3) i)
  have he (v : Fin 3 → F) : ℓ v = ∑ i, c i * v i := by
    conv_lhs => rw [← (Pi.basisFun F (Fin 3)).sum_repr v]
    simp [c, mul_comm]
  refine ⟨c, ?_, fun g => (he (B g)).symm.trans ((W.mem_dualAnnihilator ℓ).mp hℓ _ (hmem g))⟩
  intro hc
  apply hn
  ext v
  simp [he, hc]

end PochhammerH3

end
end

-- Compatible triples of algebraic units.
section

open Set NumberField
open scoped NumberField

noncomputable section
namespace PochhammerH3

def invChoice {K : Type*} [Inv K] (b : Bool) (x : K) : K :=
  if b then x⁻¹ else x

def unitValue (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) : K :=
  ↑(Units.map (algebraMap (𝓞 K) K).toMonoidHom u)

@[simp] theorem unitValue_one (K : Type*) [Field K] [NumberField K] :
    unitValue K 1 = 1 := by simp [unitValue]

@[simp] theorem unitValue_mul (K : Type*) [Field K] [NumberField K] (u v : (𝓞 K)ˣ) :
    unitValue K (u * v) = unitValue K u * unitValue K v := by simp [unitValue]

@[simp] theorem unitValue_inv (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    unitValue K u⁻¹ = (unitValue K u)⁻¹ := by simp [unitValue]

theorem unitValue_ne (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    unitValue K u ≠ 0 := Units.ne_zero _

theorem unitValue_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (unitValue K) := by
  intro a b h
  apply Units.ext
  exact Subtype.val_injective h

theorem unit_of_same_residue {R : Type*} [CommRing R] [IsDomain R]
    {a b D : R} (ha : a ∣ D) (hb : b ∣ D)
    (he : Ideal.Quotient.mk (Ideal.span {D}) a =
      Ideal.Quotient.mk (Ideal.span {D}) b) :
    ∃ e : Rˣ, a = b * (e : R) := by
  have hs : a - b ∈ Ideal.span {D} := (Ideal.Quotient.eq.mp he)
  have hd : D ∣ a - b := Ideal.mem_span_singleton.mp hs
  have ha' : a ∣ b := by
    have H := dvd_sub (dvd_refl a) (ha.trans hd)
    simpa only [sub_sub_cancel] using H
  have hb' : b ∣ a := by
    have H := dvd_add (hb.trans hd) (dvd_refl b)
    simpa only [sub_add_cancel] using H
  obtain ⟨e, h⟩ := associated_of_dvd_dvd hb' ha'
  exact ⟨e, h.symm⟩

theorem unit_log_relation {K F : Type*} [Field K] [NumberField K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    (eC : K →+* ℂ) (eP : K →+* F)
    (p : (K →+* ℂ) → Fin 3 → Fin 3 × Bool) (ε : ℝ) (L : F → F)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (h₀ : L 1 = 0)
    (hL : ∀ x y, ‖x - 1‖ < ε → ‖y - 1‖ < ε → L (x * y) = L x + L y) :
    ∃ c : Fin 3 → F, c ≠ 0 ∧ ∀ u : Fin 3 → (𝓞 K)ˣ,
      (∀ σ i, σ (unitValue K (u i)) =
        invChoice (p σ i).2 (eC (unitValue K (u (p σ i).1)))) →
      ‖eC (unitValue K (u 1))‖ = ‖eC (unitValue K (u 2))‖ →
      (∀ i, ‖eP (unitValue K (u i)) - 1‖ < ε) →
      ∑ i, c i * L (eP (unitValue K (u i))) = 0 := by
  classical
  let G : Subgroup (Fin 3 → (𝓞 K)ˣ) := {
    carrier := {u |
      (∀ σ i, σ (unitValue K (u i)) =
        invChoice (p σ i).2 (eC (unitValue K (u (p σ i).1)))) ∧
      ‖eC (unitValue K (u 1))‖ = ‖eC (unitValue K (u 2))‖ ∧
      (∀ i, ‖eP (unitValue K (u i)) - 1‖ < ε)}
    one_mem' := by simp [invChoice, hε]
    mul_mem' := by
      intro a b ha hb
      rcases ha with ⟨ha, ha', ha''⟩
      rcases hb with ⟨hb, hb', hb''⟩
      refine ⟨fun σ i => ?_, ?_, fun i => ?_⟩
      · simp only [Pi.mul_apply, unitValue_mul, map_mul, ha σ i, hb σ i]
        cases (p σ i).2 <;> simp [invChoice, mul_inv_rev, mul_comm]
      · simp only [Pi.mul_apply, unitValue_mul, map_mul, norm_mul, ha', hb']
      · simpa only [Pi.mul_apply, unitValue_mul, map_mul] using principal_mul hε₁ (ha'' i) (hb'' i)
    inv_mem' := by
      intro a ha
      rcases ha with ⟨ha, ha', ha''⟩
      refine ⟨fun σ i => ?_, ?_, fun i => ?_⟩
      · simp only [Pi.inv_apply, unitValue_inv, map_inv₀, ha σ i]
        cases (p σ i).2 <;> simp [invChoice]
      · simp only [Pi.inv_apply, unitValue_inv, map_inv₀, norm_inv, ha']
      · simpa only [Pi.inv_apply, unitValue_inv, map_inv₀] using principal_inv hε₁ (ha'' i) }
  let w (g : Additive G) (i : Fin 3) := unitValue K (g.toMul.1 i)
  have hwe (g : Additive G) : ∀ σ i, σ (w g i) =
      invChoice (p σ i).2 (eC (w g (p σ i).1)) := g.toMul.2.1
  have hwr (g : Additive G) : ‖eC (w g 1)‖ = ‖eC (w g 2)‖ := g.toMul.2.2.1
  have hwp (g : Additive G) (i : Fin 3) : ‖eP (w g i) - 1‖ < ε := g.toMul.2.2.2 i
  have hwa (g h : Additive G) (i : Fin 3) : w (g + h) i = w g i * w h i := by simp [w]
  have hwo (i : Fin 3) : w 0 i = 1 := by simp [w]
  have hwn (g : Additive G) (i : Fin 3) : ‖eC (w g i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero eC).mpr (unitValue_ne K _))
  let A : Additive G →+ ℝ × ℝ := {
    toFun := fun g => (Real.log ‖eC (w g 0)‖, Real.log ‖eC (w g 1)‖)
    map_zero' := by simp [hwo]
    map_add' := fun g h => by simp [hwa, Real.log_mul, hwn] }
  let B : Additive G →+ (Fin 3 → F) := {
    toFun := fun g i => L (eP (w g i))
    map_zero' := by ext i; simp [hwo, h₀]
    map_add' := fun g h => by ext i; simp [hwa, hL _ _ (hwp g i) (hwp h i)] }
  have hBnd : ∀ g : Additive G, ‖A g‖ ≤ 1 →
      ∀ i (σ : K →+* ℂ), ‖σ (w g i)‖ ≤ Real.exp 1 := by
    intro g hg i σ
    have hs (j : Fin 3) : |Real.log ‖eC (w g j)‖| ≤ 1 := by
      change max |Real.log ‖eC (w g 0)‖| |Real.log ‖eC (w g 1)‖| ≤ 1 at hg
      fin_cases j
      · exact (le_max_left _ _).trans hg
      · exact (le_max_right _ _).trans hg
      · change |Real.log ‖eC (w g 2)‖| ≤ 1
        rw [← hwr g]
        exact (le_max_right _ _).trans hg
    have H := abs_le.mp (hs (p σ i).1)
    rw [hwe]
    cases (p σ i).2
    · simp only [invChoice, Bool.false_eq_true, ↓reduceIte]
      exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (hwn g _).symm)).mp H.2
    · simp only [invChoice, ↓reduceIte, norm_inv]
      refine (Real.log_le_iff_le_exp (inv_pos.mpr
        (lt_of_le_of_ne (norm_nonneg _) (hwn g _).symm))).mp ?_
      rw [Real.log_inv]
      linarith
  let C := {x : K | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp 1}
  have hC : C.Finite := NumberField.Embeddings.finite_of_norm_le K ℂ _
  have hbox : (Set.pi (Set.univ : Set (Fin 3)) (fun _ => C)).Finite :=
    Set.Finite.pi (fun _ => hC)
  have winj : Function.Injective w := by
    intro a b h
    apply Additive.toMul.injective
    apply Subtype.ext
    funext i
    exact unitValue_injective K (congrFun h i)
  have hfin : {g : Additive G | ‖A.toIntLinearMap g‖ ≤ 1}.Finite := by
    refine (hbox.preimage winj.injOn).subset ?_
    intro g hg
    intro i _
    refine ⟨?_, hBnd g hg i⟩
    exact RingOfIntegers.isIntegral_coe (g.toMul.1 i : 𝓞 K)
  obtain ⟨c, hc, H⟩ := padic_rank_two A.toIntLinearMap B.toIntLinearMap hfin
  refine ⟨c, hc, fun u h₁ h₂ h₃ => ?_⟩
  exact H (Additive.ofMul (⟨u, h₁, h₂, h₃⟩ : G))

end PochhammerH3

end
end

-- Analytic square root branches and their logarithmic derivatives.
section

open Filter
open scoped Topology

noncomputable section
namespace PochhammerH3

def plusPair {F : Type*} [Add F] (v : Fin 3 → F) (i : Fin 3) : F :=
  v (i + 1) + v (i + 2)

def minusPair {F : Type*} [Sub F] (v : Fin 3 → F) (i : Fin 3) : F :=
  v (i + 1) - v (i + 2)

theorem plus_minus {F : Type*} [CommRing F] (v : Fin 3 → F) (i : Fin 3) :
    plusPair v i * minusPair v i = v (i + 1) ^ 2 - v (i + 2) ^ 2 := by
  unfold plusPair minusPair
  ring

theorem three_moments {F : Type*} [Field F] (v b : Fin 3 → F)
    (hv : Function.Injective v)
    (h₀ : ∑ i, b i = 0) (h₁ : ∑ i, b i * v i = 0) (h₂ : ∑ i, b i * v i ^ 2 = 0) :
    b = 0 := by
  ext i
  have hj : i ≠ i + 1 := by fin_cases i <;> decide
  have hk : i ≠ i + 2 := by fin_cases i <;> decide
  apply (mul_eq_zero.mp (?_ : b i * ((v i - v (i + 1)) * (v i - v (i + 2))) = 0)).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr (hv.ne hj)) (sub_ne_zero.mpr (hv.ne hk)))
  have e : b i * ((v i - v (i + 1)) * (v i - v (i + 2))) =
      (∑ k, b k * v k ^ 2) - (v (i + 1) + v (i + 2)) * (∑ k, b k * v k) +
        (v (i + 1) * v (i + 2)) * (∑ k, b k) := by
    fin_cases i <;> simp [Fin.sum_univ_three, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) + 2 = 1 by decide, show (1 : Fin 3) + 2 = 0 by decide] <;> ring
  rw [e, h₀, h₁, h₂]
  ring

theorem analytic_square_branch {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [CharZero F] (a u w : F) (hw : w ^ 2 = 4 * a + u) (h₀ : w ≠ 0) :
    ∃ f : F → F, f a = w ∧ AnalyticAt F f a ∧ (∀ᶠ t in 𝓝 a, f t ^ 2 = 4 * t + u) := by
  let g : F → F := fun z => z ^ 2
  have hg : AnalyticAt F g w := by fun_prop
  have hd : deriv g w ≠ 0 := by
    have h := (hasDerivAt_id w).pow 2
    change HasDerivAt g _ w at h
    rw [h.deriv]
    simpa using h₀
  let invG := hg.hasStrictDerivAt.localInverse g (deriv g w) w hd
  have hinv := hg.hasStrictDerivAt.eventually_right_inverse hd
  have ha : AnalyticAt F (fun t => 4 * t + u) a := by fun_prop
  refine ⟨fun t => invG (4 * t + u), ?_, ?_, ?_⟩
  · change invG (4 * a + u) = w
    rw [← hw]
    exact (hg.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  · have H := hg.analyticAt_localInverse hd
    change AnalyticAt F invG (w ^ 2) at H
    rw [hw] at H
    exact H.comp (f := fun t : F => 4 * t + u) ha
  · change ∀ᶠ z in 𝓝 (w ^ 2), (invG z) ^ 2 = z at hinv
    rw [hw] at hinv
    exact ha.continuousAt.eventually hinv

theorem no_local_log_relation {F : Type*} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    (a : F) (u b c : Fin 3 → F) (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (s : Fin 3 → F → F) (sa : ∀ i, AnalyticAt F (s i) a) (s₀ : ∀ i, s i a ≠ 0)
    (hs : ∀ᶠ t in 𝓝 a, ∀ i, s i t ^ 2 = 4 * t + u i)
    (L : F → F)
    (hL : ∀ᶠ t in 𝓝 a, ∀ i,
      HasDerivAt L (plusPair (fun j => s j t) i / b i)⁻¹
        (plusPair (fun j => s j t) i / b i))
    (hzero : (fun t => ∑ i, c i * L (plusPair (fun j => s j t) i / b i)) =ᶠ[𝓝 a] 0) :
    c = 0 := by
  have hsN : ∀ᶠ t in 𝓝 a, ∀ i, s i t ≠ 0 :=
    Filter.eventually_all.mpr fun i =>
      (sa i).continuousAt.eventually_ne (s₀ i)
  have hsA : ∀ᶠ t in 𝓝 a, ∀ i, AnalyticAt F (s i) t :=
    Filter.eventually_all.mpr fun i => (sa i).eventually_analyticAt
  have hsSq : ∀ᶠ t in 𝓝 a, ∀ᶠ x in 𝓝 t, ∀ i, s i x ^ 2 = 4 * x + u i :=
    eventually_eventually_nhds.mpr hs
  have hd : ∀ᶠ t in 𝓝 a, ∀ i, HasDerivAt (s i) (2 / s i t) t := by
    filter_upwards [hsN, hsA, hsSq] with t ht hA hSq
    intro i
    have hSq' : (fun x => s i x ^ 2) =ᶠ[𝓝 t] (fun x => 4 * x + u i) :=
      hSq.mono fun x hx => hx i
    have hf : HasDerivAt (fun x : F => 4 * x + u i) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : F)).add_const (u i)
    have he := ((hSq'.hasDerivAt_iff.mp ((hA i).differentiableAt.hasDerivAt.pow 2))).unique hf
    have hEq : deriv (s i) t = 2 / s i t := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
      apply (eq_div_iff (ht i)).mpr
      linear_combination he / 2
    rw [← hEq]
    exact (hA i).differentiableAt.hasDerivAt
  have hlogD : ∀ᶠ t in 𝓝 a, ∀ i, HasDerivAt
      (fun y => L (plusPair (fun j => s j y) i / b i))
      (2 / (s (i + 1) t * s (i + 2) t)) t := by
    filter_upwards [hsN, hs, hd, hL] with t ht hSq hDt hLt
    intro i
    have hplus : plusPair (fun j => s j t) i ≠ 0 := by
      intro H
      have he : s (i + 1) t = -s (i + 2) t := eq_neg_of_add_eq_zero_left H
      have he' : u (i + 1) = u (i + 2) := by
        linear_combination (hSq (i + 2)) - (hSq (i + 1)) +
          (s (i + 1) t - s (i + 2) t) * he
      exact (show i + 1 ≠ i + 2 by fin_cases i <;> decide) (hu he')
    have hc : 2 / (s (i + 1) t * s (i + 2) t) =
      ((s (i+1) t + s (i+2) t) / b i)⁻¹ *
        ((2 / s (i+1) t + 2 / s (i+2) t) / b i) := by
      have he : s (i + 1) t + s (i + 2) t ≠ 0 := hplus
      field_simp [ht (i+1), ht (i+2), he, hb i]
      ring
    rw [hc]
    exact (hLt i).comp t (((hDt (i + 1)).add (hDt (i + 2))).div_const (b i))
  have hf₁ : (fun t => ∑ i, c i * s i t) =ᶠ[𝓝 a] 0 := by
    filter_upwards [hlogD, hsN, eventually_eventually_nhds.mpr hzero] with t hdt hnt hz
    change (fun x => ∑ i, c i * L (plusPair (fun j => s j x) i / b i)) =ᶠ[𝓝 t]
      (fun _ : F => 0) at hz
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdt i).const_mul (c i)
    have H := (hz.hasDerivAt_iff.mp h).unique (hasDerivAt_const t (0 : F))
    change (∑ i, c i * (2 / (s (i+1) t * s (i+2) t))) = 0 at H
    change (∑ i, c i * s i t) = 0
    have hh (i : Fin 3) : (s 0 t * s 1 t * s 2 t / 2) *
        (c i * (2 / (s (i+1) t * s (i+2) t))) = c i * s i t := by
      fin_cases i <;>
        simp [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide,
          show (1 : Fin 3) + 2 = 0 by decide] <;>
        field_simp [hnt 0, hnt 1, hnt 2]
    have hh' := congrArg (fun z => (s 0 t * s 1 t * s 2 t / 2) * z) H
    simpa [Finset.mul_sum, hh] using hh'
  have hf₂ : (fun t => ∑ i, c i * (s i t)⁻¹) =ᶠ[𝓝 a] 0 := by
    filter_upwards [hd, eventually_eventually_nhds.mpr hf₁] with t hdt hz
    change (fun x => ∑ i, c i * s i x) =ᶠ[𝓝 t] (fun _ : F => 0) at hz
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdt i).const_mul (c i)
    have H := (hz.hasDerivAt_iff.mp h).unique (hasDerivAt_const t (0 : F))
    have hE : (∑ i, c i * (2 / s i t)) = 2 * ∑ i, c i * (s i t)⁻¹ := by
      rw [Finset.mul_sum]
      congr 1
      ext i
      rw [div_eq_mul_inv]
      ring
    rw [hE, mul_eq_zero] at H
    exact H.resolve_left (by norm_num)
  have hf₃ : (∑ i, c i / s i a ^ 3) = 0 := by
    have hda (i : Fin 3) : HasDerivAt (fun t => (s i t)⁻¹) (-2 / s i a ^ 3) a := by
      have he : -2 / s i a ^ 3 = -(2 / s i a) / s i a ^ 2 := by
        field_simp [s₀ i]
      rw [he]
      exact (hd.self_of_nhds i).inv (s₀ i)
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hda i).const_mul (c i)
    have H := (hf₂.hasDerivAt_iff.mp h).unique (hasDerivAt_const a (0 : F))
    have hE : (∑ i, c i * (-2 / s i a ^ 3)) = -2 * ∑ i, c i / s i a ^ 3 := by
      rw [Finset.mul_sum]
      congr 1
      ext i
      ring
    rw [hE, mul_eq_zero] at H
    exact H.resolve_left (by norm_num)
  let d : Fin 3 → F := fun i => c i / s i a ^ 3
  let v : Fin 3 → F := fun i => s i a ^ 2
  have hI : Function.Injective v := fun i j e => hu (by
    change s i a ^ 2 = s j a ^ 2 at e
    rw [hs.self_of_nhds i, hs.self_of_nhds j] at e
    exact add_left_cancel e)
  have hm₁ : (∑ i, d i * v i) = 0 := by
    calc
      _ = ∑ i, c i * (s i a)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d, v]
        field_simp [s₀ i]
      _ = 0 := hf₂.self_of_nhds
  have hm₂ : (∑ i, d i * v i ^ 2) = 0 := by
    calc
      _ = ∑ i, c i * s i a := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d, v]
        field_simp [s₀ i]
      _ = 0 := hf₁.self_of_nhds
  have h := three_moments v d hI hf₃ hm₁ hm₂
  ext i
  have hi := congrFun h i
  exact (div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero _ (s₀ i))

end PochhammerH3

end
end

-- The finite embedding patterns of the pair sums.
section

open Set NumberField
open scoped NumberField

noncomputable section
namespace PochhammerH3

def signed {K : Type*} [Neg K] (b : Bool) (x : K) : K := if b then -x else x

def signedPair {K : Type*} [Add K] [Sub K] [Neg K]
    (s : Fin 3 → K) (p : Fin 3 × Bool × Bool) : K :=
  signed p.2.2 (if p.2.1 then minusPair s p.1 else plusPair s p.1)

theorem signed_add_is_pair {K : Type*} [AddCommGroup K] (s : Fin 3 → K)
    (j k : Fin 3) (hjk : j ≠ k) (a b : Bool) :
    ∃ p : Fin 3 × Bool × Bool, signed a (s j) + signed b (s k) = signedPair s p := by
  have h (j k : Fin 3) (hj : j ≠ k) :
      ∃ i : Fin 3, (j = i+1 ∧ k = i+2) ∨ (j = i+2 ∧ k = i+1) := by
    fin_cases j <;> fin_cases k <;> first | exact (hj rfl).elim | decide
  obtain ⟨i, h | h⟩ := h j k hjk
  · rcases h with ⟨rfl,rfl⟩
    cases a <;> cases b
    · exact ⟨(i,false,false), rfl⟩
    · exact ⟨(i,true,false), by simp [signedPair, signed, minusPair, sub_eq_add_neg]⟩
    · exact ⟨(i,true,true), by simp [signedPair, signed, minusPair, sub_eq_add_neg, add_comm]⟩
    · exact ⟨(i,false,true), by simp [signedPair, signed, plusPair, add_comm]⟩
  · rcases h with ⟨rfl,rfl⟩
    cases a <;> cases b
    · exact ⟨(i,false,false), by simp [signedPair, signed, plusPair, add_comm]⟩
    · exact ⟨(i,true,true), by simp [signedPair, signed, minusPair, sub_eq_add_neg, add_comm]⟩
    · exact ⟨(i,true,false), by simp [signedPair, signed, minusPair, sub_eq_add_neg, add_comm]⟩
    · exact ⟨(i,false,true), by simp [signedPair, signed, plusPair, add_comm]⟩

theorem difference_pattern {K : Type*} [Field K] [CharZero K]
    (ιC : K →+* ℂ) (u s : Fin 3 → K) (x : ℤ)
    (hu : Function.Injective u) (h : ∀ i, s i ^ 2 = 4 * (x : K) + u i)
    (hc : ∀ σ : K →+* ℂ, ∀ i, ∃ j, σ (u i) = ιC (u j)) :
    ∃ p : (K →+* ℂ) → Fin 3 → Fin 3 × Bool × Bool,
      ∀ σ i, σ (plusPair s i) = signedPair (ιC ∘ s) (p σ i) := by
  classical
  have H (σ : K →+* ℂ) (i : Fin 3) :
      ∃ p, σ (plusPair s i) = signedPair (ιC ∘ s) p := by
    obtain ⟨j,hj⟩ := hc σ (i+1)
    obtain ⟨k,hk⟩ := hc σ (i+2)
    have hne : j ≠ k := by
      intro H
      apply (show i+1 ≠ i+2 by fin_cases i <;> decide)
      exact hu (σ.injective (hj.trans ((congrArg (ιC ∘ u) H).trans hk.symm)))
    have he (i j : Fin 3) (hj : σ (u i) = ιC (u j)) :
        ∃ b, σ (s i) = signed b (ιC (s j)) := by
      have H : σ (s i) ^ 2 = ιC (s j) ^ 2 := by
        rw [← map_pow, ← map_pow, h i, h j]
        simp [hj, map_ofNat]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with hp | hn
      · exact ⟨false,hp⟩
      · exact ⟨true,hn⟩
    obtain ⟨b,hb⟩ := he (i+1) j hj
    obtain ⟨c,hc⟩ := he (i+2) k hk
    rw [plusPair, map_add, hb, hc]
    exact signed_add_is_pair (ιC ∘ s) j k hne b c
  choose p hp using H
  exact ⟨p,hp⟩

theorem pair_ne_zero {K : Type*} [Field K] (u s : Fin 3 → K) (x : K)
    (hu : Function.Injective u) (h : ∀ i, s i ^ 2 = x + u i) (i : Fin 3) :
    plusPair s i ≠ 0 ∧ minusPair s i ≠ 0 := by
  have H : plusPair s i * minusPair s i ≠ 0 := by
    rw [plus_minus, h, h, add_sub_add_left_eq_sub]
    exact sub_ne_zero.mpr (hu.ne (by fin_cases i <;> decide))
  exact ⟨fun h => H (by rw [h,zero_mul]), fun h => H (by rw [h,mul_zero])⟩

theorem pair_ratio_pattern {K : Type*} [Field K] [CharZero K]
    (ιC : K →+* ℂ) (u s t : Fin 3 → K) (x y : K)
    (hu : Function.Injective u)
    (hs : ∀ i, s i ^ 2 = x + u i) (ht : ∀ i, t i ^ 2 = y + u i)
    (p : (K →+* ℂ) → Fin 3 → Fin 3 × Bool × Bool)
    (h₁ : ∀ σ i, σ (plusPair s i) = signedPair (ιC ∘ s) (p σ i))
    (h₂ : ∀ σ i, σ (plusPair t i) = signedPair (ιC ∘ t) (p σ i))
    (σ : K →+* ℂ) (i : Fin 3) :
    σ (plusPair s i / plusPair t i) =
      invChoice (p σ i).2.1 (ιC (plusPair s (p σ i).1 / plusPair t (p σ i).1)) := by
  rw [map_div₀, h₁, h₂]
  generalize hh : p σ i = pp
  obtain ⟨j,a,b⟩ := pp
  have he : minusPair s j / minusPair t j = (plusPair s j / plusPair t j)⁻¹ := by
    have hs₀ := pair_ne_zero u s x hu hs j
    have ht₀ := pair_ne_zero u t y hu ht j
    have hss := plus_minus s j
    have htt := plus_minus t j
    rw [hs, hs, add_sub_add_left_eq_sub] at hss
    rw [ht, ht, add_sub_add_left_eq_sub] at htt
    rw [inv_div]
    apply (div_eq_div_iff ht₀.2 hs₀.1).mpr
    linear_combination hss - htt
  have hm (v : Fin 3 → K) :
      ιC (plusPair v j) = plusPair (ιC ∘ v) j ∧
      ιC (minusPair v j) = minusPair (ιC ∘ v) j := by
    simp [plusPair, minusPair, Function.comp_apply]
  cases a <;> cases b <;>
    simp only [signedPair, signed, invChoice, ↓reduceIte, Bool.false_eq_true, neg_div_neg_eq,
      ← (hm s).1, ← (hm t).1, ← (hm s).2, ← (hm t).2, ← map_div₀, he, map_inv₀]

theorem pair_dvd_constant {K : Type*} [Field K] [NumberField K]
    (u s : Fin 3 → K) (x : K)
    (hs : ∀ i, s i ^ 2 = x + u i)
    (h : ∀ i, IsIntegral ℤ (s i))
    (D : ℤ) (hD : ((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2)) ^ 2 = (D : K)) (i : Fin 3) :
    (⟨plusPair s i, (h (i+1)).add (h (i+2))⟩ : 𝓞 K) ∣ (D : 𝓞 K) := by
  let S : Fin 3 → 𝓞 K := fun j => ⟨s j, h j⟩
  let A : Fin 3 → 𝓞 K := fun j => plusPair S j
  let B : Fin 3 → 𝓞 K := fun j => minusPair S j
  have hAB : ((A 0 * B 0) * (A 1 * B 1) * (A 2 * B 2)) ^ 2 = (D : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    change ((plusPair s 0 * minusPair s 0) * (plusPair s 1 * minusPair s 1) *
      (plusPair s 2 * minusPair s 2)) ^ 2 = (D : K)
    simp only [plus_minus, hs, add_sub_add_left_eq_sub]
    convert hD using 1
    change (((u 1 - u 2) * (u 2 - u 0)) * (u 0 - u 1)) ^ 2 = _
    ring
  change A i ∣ (D : 𝓞 K)
  rw [← hAB]
  apply dvd_pow ?_ (by decide : 2 ≠ 0)
  fin_cases i
  · exact (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  · exact (dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  · exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)

end PochhammerH3

end
end

-- Skolem's method rules out a 2-adic accumulation.
section

open Filter NumberField Set
open scoped Topology NumberField

noncomputable section
namespace PochhammerH3

theorem analytic_branches_frequently {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [CharZero F] [IsAlgClosed F] (a : F)
    (q : ℕ → F) (hq : Tendsto q atTop (𝓝 a)) (u : Fin 3 → F)
    (s : ℕ → Fin 3 → F) (hs : ∀ n i, s n i ^ 2 = 4 * q n + u i)
    (hu : ∀ i, 4 * a + u i ≠ 0) :
    ∃ f : Fin 3 → F → F, (∀ i, AnalyticAt F (f i) a ∧ f i a ≠ 0) ∧
      (∀ᶠ t in 𝓝 a, ∀ i, f i t ^ 2 = 4 * t + u i) ∧
      (∃ᶠ n in atTop, ∀ i, s n i = f i (q n)) := by
  classical
  have hw (i : Fin 3) := IsAlgClosed.exists_pow_nat_eq (4 * a + u i) (show 0 < 2 by decide)
  choose w hw using hw
  have hw₀ (i : Fin 3) : w i ≠ 0 := by
    intro h
    exact hu i (by simpa [h] using (hw i).symm)
  have hB (i : Fin 3) := analytic_square_branch a (u i) (w i) (hw i) (hw₀ i)
  choose f hf hfa hfs using hB
  have Hp : ∀ᶠ n in atTop, ∃ choice : Fin 3 → Bool, ∀ i, s n i = signed (choice i) (f i (q n)) := by
    filter_upwards [hq.eventually (Filter.eventually_all.mpr hfs)] with n hn
    have H (i : Fin 3) : ∃ b, s n i = signed b (f i (q n)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hs n i).trans (hn i).symm) with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    choose b hb using H
    exact ⟨b,hb⟩
  obtain ⟨b,hb⟩ := Filter.frequently_exists.mp Hp.frequently
  refine ⟨fun i t => signed (b i) (f i t), ?_, ?_, hb⟩
  · intro i
    cases h : b i
    · simpa [signed, h, hf i] using And.intro (hfa i) (hw₀ i)
    · simpa [signed, h, hf i] using And.intro (hfa i).fun_neg (neg_ne_zero.mpr (hw₀ i))
  · filter_upwards [Filter.eventually_all.mpr hfs] with x hx
    intro i
    cases b i <;> simp [signed, hx i]

theorem log_units_contradiction {K F : Type*} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [CharZero F] [IsAlgClosed F]
    (eP : K →+* F) (eC : K →+* ℂ) (p : (K →+* ℂ) → Fin 3 → Fin 3 × Bool)
    (a : F) (q : ℕ → F) (hqi : Function.Injective q) (hq : Tendsto q atTop (𝓝 a))
    (u : Fin 3 → F) (hu : Function.Injective u) (hu₀ : ∀ i, 4 * a + u i ≠ 0)
    (s : ℕ → Fin 3 → K) (hs : ∀ n i, eP (s n i) ^ 2 = 4 * q n + u i)
    (hR : 0 < (NormedSpace.expSeries F F).radius)
    (hUnits : ∀ n m, ∃ v : Fin 3 → (𝓞 K)ˣ,
      (∀ i, unitValue K (v i) = plusPair (s n) i / plusPair (s m) i) ∧
      (∀ σ i, σ (unitValue K (v i)) = invChoice (p σ i).2 (eC (unitValue K (v (p σ i).1)))) ∧
      ‖eC (unitValue K (v 1))‖ = ‖eC (unitValue K (v 2))‖) :
    False := by
  classical
  obtain ⟨ε,L,hε,hε₁,hL₀,hLa,hLm⟩ := exists_local_log hR
  obtain ⟨c,hc,hLrel⟩ := unit_log_relation eC eP p ε L hε hε₁ hL₀ hLm
  obtain ⟨f,hf,hsq,hfr⟩ := analytic_branches_frequently a q hq u (fun n i => eP (s n i)) hs hu₀
  let d (i : Fin 3) (x : F) := plusPair (fun j => f j x) i
  have hda (i : Fin 3) : AnalyticAt F (d i) a := (hf (i+1)).1.add (hf (i+2)).1
  have hd0 (i : Fin 3) : d i a ≠ 0 :=
    (pair_ne_zero u (fun j => f j a) (4*a) hu hsq.self_of_nhds i).1
  have hft : ∀ᶠ x in 𝓝 a, ∀ i, d i x ≠ 0 ∧ ‖d i a / d i x - 1‖ < ε :=
    Filter.eventually_all.mpr fun i => by
      have H := (continuousAt_const (y := d i a)).div (hda i).continuousAt (hd0 i)
      have H' : ∀ᶠ x in 𝓝 a, d i a / d i x ∈ Metric.ball 1 ε :=
        H (by
          change Metric.ball 1 ε ∈ 𝓝 (d i a / d i a)
          rw [div_self (hd0 i)]
          exact Metric.ball_mem_nhds _ hε)
      exact ((hda i).continuousAt.eventually_ne (hd0 i)).and
        (by simpa [Metric.mem_ball, dist_eq_norm] using H')
  obtain ⟨m,hm,hm'⟩ := (hfr.and_eventually (hq.eventually hft)).exists
  let b (i : Fin 3) := d i (q m)
  have hb (i : Fin 3) : b i ≠ 0 := (hm' i).1
  have hclose : ∀ᶠ x in 𝓝 a, ∀ i, ‖d i x / b i - 1‖ < ε :=
    Filter.eventually_all.mpr fun i => by
      have H : ∀ᶠ x in 𝓝 a, d i x / b i ∈ Metric.ball 1 ε :=
        ((hda i).continuousAt.div_const (b i))
          (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm, b] using (hm' i).2))
      simpa [Metric.mem_ball, dist_eq_norm] using H
  let Fsum (x : F) := ∑ i, c i * L (d i x / b i)
  have hfa : AnalyticAt F Fsum a := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul ((hLa _ (hclose.self_of_nhds i)).1.comp
      (f := fun x => d i x / b i)
      ((hda i).div_const (c := b i)))
  have hFev : ∃ᶠ n in atTop, Fsum (q n) = 0 := by
    apply (hfr.and_eventually (hq.eventually hclose)).mono
    rintro n ⟨hn, hn'⟩
    obtain ⟨v,hv,hvp,hvC⟩ := hUnits n m
    have hID (i : Fin 3) : eP (unitValue K (v i)) = d i (q n) / b i := by
      simp [hv, b, d, plusPair, ← hn, ← hm]
    have hh := hLrel v hvp hvC (fun i => by rw [hID]; exact hn' i)
    simpa [Fsum, hID] using hh
  have hneq : ∀ᶠ n in atTop, q n ≠ a := by
    rw [← Nat.cofinite_eq_atTop]
    exact ((finite_singleton a).preimage hqi.injOn).compl_mem_cofinite
  have hqt : Tendsto q atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨hq, hneq⟩
  have hzero : Fsum =ᶠ[𝓝 a] 0 :=
    (hfa.frequently_eq_iff_eventually_eq analyticAt_const).mp
      (hqt.frequently hFev)
  exact hc (no_local_log_relation a u b c hu hb f (fun i => (hf i).1)
    (fun i => (hf i).2) hsq L (hclose.mono fun _ hx i => (hLa _ (hx i)).2) hzero)

end PochhammerH3

end
end

-- Apply the accumulation argument to the original equation.
section

open Set Filter NumberField NormedSpace
open scoped Topology NumberField ComplexConjugate NNReal

noncomputable section
namespace PochhammerH3

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem padic_cubic_ne (a : ℚ_[2]) (ha : ‖a‖ ≤ 1) :
    4 * a ^ 3 - 4 * a + 9 ≠ 0 := by
  intro h
  let b : ℤ_[2] := ⟨a,ha⟩
  have hb : (4 : ℤ_[2]) * b ^ 3 - 4 * b + 9 = 0 := by
    apply PadicInt.ext
    change 4 * a ^ 3 - 4 * a + 9 = 0
    exact h
  have hh := congrArg (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) hb
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hh
  have h₄ : (4 : ZMod 2) = 0 := by decide
  have h₉ : (9 : ZMod 2) = 1 := by decide
  simpa only [h₄, h₉, zero_mul, sub_zero, zero_add, one_ne_zero] using hh

theorem cubic_image_pattern {K : Type*} [Field K] [CharZero K] (u : Fin 3 → K)
    (eC : K →+* ℂ) (h₀ : u 0 + u 1 + u 2 = 0)
    (h₁ : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 = -16)
    (h₂ : u 0 * u 1 * u 2 = 144) (σ : K →+* ℂ) (i : Fin 3) :
    ∃ j, σ (u i) = eC (u j) := by
  have hroot : (u i) ^ 3 - 16 * u i - 144 = 0 := by
    rw [← cubic_prod_of_sym u h₀ h₁ h₂]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hroot' := congrArg σ hroot
  simp only [map_sub, map_pow, map_mul, map_zero, map_ofNat] at hroot'
  let v := eC ∘ u
  have hm₀ : v 0 + v 1 + v 2 = 0 := by simpa [v] using congrArg eC h₀
  have hm₁ : v 0 * v 1 + v 0 * v 2 + v 1 * v 2 = -16 := by
    simpa [v, map_ofNat] using congrArg eC h₁
  have hm₂ : v 0 * v 1 * v 2 = 144 := by simpa [v, map_ofNat] using congrArg eC h₂
  rw [← cubic_prod_of_sym v hm₀ hm₁ hm₂, Finset.prod_eq_zero_iff] at hroot'
  obtain ⟨j,_,hj⟩ := hroot'
  exact ⟨j,sub_eq_zero.mp hj⟩

theorem no_integral_accumulation {K F : Type*} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [CharZero F] [IsAlgClosed F]
    (eQ : ℚ_[2] →+* F) (hQ : Continuous eQ) (eP : K →+* F)
    (hR : 0 < (NormedSpace.expSeries F F).radius)
    (eC : K →+* ℂ) (u : Fin 3 → K) (hui : Function.Injective u)
    (h₀ : u 0 + u 1 + u 2 = 0) (h₁ : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 = -16)
    (h₂ : u 0 * u 1 * u 2 = 144)
    (P : ℕ → ℤ) (hPi : Function.Injective P) (s : ℕ → Fin 3 → K)
    (hs' : ∀ n i, s n i ^ 2 = 4 * (P n : K) + u i)
    (pat : (K →+* ℂ) → Fin 3 → Fin 3 × Bool)
    (hUnits : ∀ n m, ∃ v : Fin 3 → (𝓞 K)ˣ,
      (∀ i, unitValue K (v i) = plusPair (s n) i / plusPair (s m) i) ∧
      (∀ σ i, σ (unitValue K (v i)) =
        invChoice (pat σ i).2 (eC (unitValue K (v (pat σ i).1)))) ∧
      ‖eC (unitValue K (v 1))‖ = ‖eC (unitValue K (v 2))‖) :
    False := by
  classical
  have hcomp (n : ℕ) : (P n : ℚ_[2]) ∈ Metric.closedBall 0 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using Padic.norm_int_le_one (p := 2) (P n)
  obtain ⟨a, ha, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℚ_[2]) 1).tendsto_subseq hcomp
  let X : ℕ → ℤ := P ∘ φ
  have hXi : Function.Injective X := hPi.comp hφ.injective
  let Q (n : ℕ) : F := (X n : F)
  have hQi : Function.Injective Q := fun n m h => hXi (Int.cast_injective h)
  let a' : F := eQ a
  have hQt : Tendsto Q atTop (𝓝 a') := by
    simpa [Q, X, a', Function.comp_def] using
      ((hQ.continuousAt (x := a)).tendsto.comp hφt)
  have huP (i : Fin 3) : 4 * a' + eP (u i) ≠ 0 := by
    have h := padic_cubic_ne a (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha)
    have hp (w : F) :
        (∏ i, (4 * w + eP (u i))) = 16 * (4*w^3-4*w+9) := by
      have H₀ := congrArg eP h₀
      have H₁ := congrArg eP h₁
      have H₂ := congrArg eP h₂
      simp only [map_add, map_mul, map_zero, map_neg, map_ofNat] at H₀ H₁ H₂
      rw [Fin.prod_univ_three]
      linear_combination 16*w^2*H₀ + 4*w*H₁ + H₂
    intro H
    have he : (∏ j : Fin 3, (4 * a' + eP (u j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) H
    rw [hp] at he
    have he' : 4 * a' ^ 3 - 4 * a' + 9 = 0 :=
      (mul_eq_zero.mp he).resolve_left (by norm_num)
    exact h (eQ.injective (by
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, a'] using he'))
  have hS (n : ℕ) (i : Fin 3) : eP (s (φ n) i) ^ 2 = 4 * Q n + eP (u i) := by
    have hh := congrArg eP (hs' (φ n) i)
    simpa only [map_pow, map_mul, map_intCast, map_ofNat, map_add, Q, X, Function.comp_apply] using hh
  refine log_units_contradiction eP eC pat a' Q hQi hQt (eP ∘ u)
    (eP.injective.comp hui) huP (fun n => s (φ n)) hS hR (fun n m => hUnits (φ n) (φ m))

theorem no_infinite_pair_system {K F : Type*} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [CharZero F] [IsAlgClosed F]
    (eQ : ℚ_[2] →+* F) (hQ : Continuous eQ) (eP : K →+* F)
    (hR : 0 < (NormedSpace.expSeries F F).radius)
    (S : Set ℤ) (hinf : S.Infinite) (eC : K →+* ℂ)
    (u : Fin 3 → K) (hui : Function.Injective u)
    (h₀ : u 0 + u 1 + u 2 = 0) (h₁ : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 = -16)
    (h₂ : u 0 * u 1 * u 2 = 144)
    (hD : ((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2)) ^ 2 = (-543488 : K))
    (s : S → Fin 3 → K) (hs' : ∀ x i, s x i ^ 2 = 4 * (x.1 : K) + u i)
    (hint : ∀ x i, IsIntegral ℤ (s x i))
    (hconj : ∀ x, conj (eC (s x 0)) = eC (s x 0) ∧
      conj (eC (s x 1)) = eC (s x 2)) : False := by
  classical
  let e := Set.Infinite.natEmbedding S hinf
  have hp (x : S) := difference_pattern eC u (s x) x.1 hui (hs' x)
    (cubic_image_pattern u eC h₀ h₁ h₂)
  choose p hp using hp
  let R := 𝓞 K
  let D : ℤ := -543488
  let I : Ideal R := Ideal.span {(D : R)}
  have hI : I ≠ ⊥ := by simp [I, D]
  haveI : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let dR (x : S) (i : Fin 3) : R :=
    ⟨plusPair (s x) i, (hint x (i+1)).add (hint x (i+2))⟩
  have hD' : ((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2)) ^ 2 = (D : K) := by
    simpa [D] using hD
  have hdD (x : S) (i : Fin 3) : dR x i ∣ (D : R) :=
    pair_dvd_constant u (s x) (4*(x.1 : K)) (hs' x) (hint x) D hD' i
  let C := ((K →+* ℂ) → Fin 3 → Fin 3 × Bool × Bool) × (Fin 3 → R ⧸ I)
  haveI : Finite C := inferInstance
  let color (x : S) : C := (p x, fun i => Ideal.Quotient.mk I (dR x i))
  have hF : ∃ᶠ n in atTop, ∃ c : C, color (e n) = c :=
    (Filter.Eventually.of_forall fun n => ⟨color (e n),rfl⟩).frequently
  obtain ⟨c,hc⟩ := Filter.frequently_exists.mp hF
  have hcI := Nat.frequently_atTop_iff_infinite.mp hc
  let sub := hcI.natEmbedding _
  let P : ℕ → S := e ∘ Subtype.val ∘ sub
  have hPi : Function.Injective P := e.injective.comp (Subtype.val_injective.comp sub.injective)
  have hPc (n : ℕ) : color (P n) = c := (sub n).2
  let pat : (K →+* ℂ) → Fin 3 → Fin 3 × Bool := fun σ i => ((c.1 σ i).1,(c.1 σ i).2.1)
  refine no_integral_accumulation eQ hQ
    eP hR eC u hui h₀ h₁ h₂ (fun n => (P n).1)
    (Subtype.val_injective.comp hPi) (fun n => s (P n)) (fun n => hs' (P n)) pat ?_
  intro n m
  have hn : color (P n) = c := hPc n
  have hm : color (P m) = c := hPc m
  have he (i : Fin 3) :
      ∃ v' : Rˣ, dR (P n) i = dR (P m) i * (v' : R) := by
    refine unit_of_same_residue (hdD _ _) (hdD _ _) ?_
    have H := congrArg (fun c : C => c.2 i) (hn.trans hm.symm)
    exact H
  choose r hr using he
  have hr' (i : Fin 3) : unitValue K (r i) = plusPair (s (P n)) i / plusPair (s (P m)) i := by
    have H := congrArg (algebraMap R K) (hr i)
    rw [map_mul] at H
    change plusPair (s (P n)) i = plusPair (s (P m)) i * unitValue K (r i) at H
    have H₀ := (pair_ne_zero u (s (P m)) _ hui (hs' (P m)) i).1
    exact (eq_div_iff H₀).mpr (by rw [H,mul_comm])
  refine ⟨r,hr',?_,?_⟩
  · intro σ i
    change σ (unitValue K (r i)) = invChoice (c.1 σ i).2.1 (eC (unitValue K (r (c.1 σ i).1)))
    rw [hr' i, hr' (c.1 σ i).1]
    have hpn : p (P n) = c.1 := congrArg Prod.fst hn
    have hpm : p (P m) = c.1 := congrArg Prod.fst hm
    exact pair_ratio_pattern eC u (s (P n)) (s (P m)) _ _ hui (hs' (P n)) (hs' (P m)) c.1
      (by simpa only [hpn] using hp (P n)) (by simpa only [hpm] using hp (P m)) σ i
  · have hstar (x : S) : conj (eC (plusPair (s x) 1)) = eC (plusPair (s x) 2) := by
      obtain ⟨hA,hB⟩ := hconj x
      have hC := congrArg (conj : ℂ →+* ℂ) hB
      simp at hC
      change eC (s x 1) = conj (eC (s x 2)) at hC
      change conj (eC (s x 2 + s x 0)) = eC (s x 0 + s x 1)
      rw [map_add, map_add, map_add]
      change conj (eC (s x 2)) + conj (eC (s x 0)) =
        eC (s x 0) + eC (s x 1)
      rw [hA, ← hC, add_comm]
    rw [hr' 1, hr' 2]
    have H : conj (eC (plusPair (s (P n)) 1 / plusPair (s (P m)) 1)) =
        eC (plusPair (s (P n)) 2 / plusPair (s (P m)) 2) := by
      simp only [map_div₀, hstar]
    rw [← H, Complex.norm_conj]

theorem number_field_embedding (K F : Type*) [Field K] [NumberField K]
    [Field F] [CharZero F] [IsAlgClosed F] : Nonempty (K →+* F) :=
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] F).toRingHom⟩

theorem curveX_finite_of_padic {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] [IsAlgClosed F]
    (eQ : ℚ_[2] →+* F) (hQ : Continuous eQ)
    (hR : 0 < (NormedSpace.expSeries F F).radius) : curveX.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding curveX hinf
  obtain ⟨u₀,v₀,hu₀,hv₀,hu,hv⟩ := exists_cubic_parameters
  obtain ⟨K,hK,s,hint,hs,hconj⟩ := squareRoots_in_common_field u₀ v₀ hu₀ hv₀ hu hv
  haveI : FiniteDimensional ℚ K := hK
  haveI : NumberField K := ⟨⟩
  let eC : K →+* ℂ := algebraMap K ℂ
  let u : Fin 3 → K := fun i => s (e 0) i ^ 2 - 4 * ((e 0).1 : K)
  have hue (i : Fin 3) : eC (u i) = cubicRoots u₀ v₀ i := by
    simp only [u, map_sub, map_pow, map_mul, map_ofNat, map_intCast]
    change (((s (e 0) i : K) : ℂ) ^ 2 - 4 * ((e 0).1 : ℂ)) = _
    rw [hs]
    ring
  have hui : Function.Injective u := fun i j h =>
    cubicRoots_injective u₀ v₀ hv₀ (by rw [← hue, ← hue, h])
  have hs' (x : curveX) (i : Fin 3) : s x i ^ 2 = 4 * (x.1 : K) + u i := by
    apply eC.injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, hue]
    exact hs x i
  obtain ⟨hU₀,hU₁,hU₂⟩ := cubicRoots_sym u₀ v₀ hu hv
  have h₀ : u 0 + u 1 + u 2 = 0 := eC.injective (by simpa [hue] using hU₀)
  have h₁ : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 = -16 :=
    eC.injective (by simpa [hue, map_ofNat] using hU₁)
  have h₂ : u 0 * u 1 * u 2 = 144 := eC.injective (by simpa [hue, map_ofNat] using hU₂)
  have hD : ((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2)) ^ 2 = (-543488 : K) := by
    apply eC.injective
    simpa [hue, map_ofNat] using cubicRoots_discr u₀ v₀ hu hv
  obtain ⟨eP⟩ := number_field_embedding K F
  exact no_infinite_pair_system eQ hQ eP hR curveX hinf eC u hui h₀ h₁ h₂ hD s hs' hint hconj


def positiveExpRadius (F : Type*) [NontriviallyNormedField F] : Prop :=
  0 < (expSeries F F).radius

theorem positiveExpRadius_of_factorial (F : Type*) [NontriviallyNormedField F] [CharZero F]
    (hpow : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ ‖(n.factorial : F)‖) :
    positiveExpRadius F := by
  let r : ℝ≥0 := 1 / 2
  have hr : (r : ENNReal) ≤ (expSeries F F).radius := by
    apply (expSeries F F).le_radius_of_bound 1
    intro n
    rw [expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, norm_inv]
    have hp : 0 < ‖(n.factorial : F)‖ := by
      exact norm_pos_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero n)
    rw [mul_comm, ← div_eq_mul_inv, div_le_one hp]
    exact hpow n
  exact lt_of_lt_of_le (by exact_mod_cast (show 0 < r by norm_num [r])) hr


theorem padic_factorial_norm_lower (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖(n.factorial : ℂ_[2])‖ := by
  have hn : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2])]
  change _ ≤ ‖((n.factorial : ℚ_[2]) : ℂ_[2])‖
  rw [PadicComplex.norm_extends', ← Rat.cast_natCast, Padic.eq_padicNorm]
  rw [padicNorm, if_neg (by exact_mod_cast hn)]
  simp only [padicValRat.of_nat, zpow_neg, zpow_natCast, ← inv_pow, one_div]
  push_cast
  exact pow_le_pow_of_le_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)
    (padicValNat_factorial_le 2 n)

set_option maxHeartbeats 8000 in
theorem padic_positiveExpRadius : positiveExpRadius ℂ_[2] :=
  positiveExpRadius_of_factorial _ padic_factorial_norm_lower

set_option maxHeartbeats 8000 in
theorem curveX_finite : curveX.Finite :=
  curveX_finite_of_padic (F := ℂ_[2]) (algebraMap ℚ_[2] ℂ_[2])
    (continuous_algebraMap ℚ_[2] ℂ_[2]) padic_positiveExpRadius

end PochhammerH3

theorem OMA.solution : OMA.R_mo_342377_R1.H3 := by
  classical
  let S : Set (ℕ × ℕ) := {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧
    (p.1 - 1) * (p.1 + 2) = Nat.ascFactorial p.2 3}
  change S.Finite
  let f : ℕ × ℕ → ℤ := fun p => (p.2 : ℤ) + 1
  have hf (a c : ℕ) (ha : 2 ≤ a) (h : (a - 1) * (a + 2) = Nat.ascFactorial c 3) :
      (a : ℤ) ^ 2 + a = ((c : ℤ) + 1) ^ 3 - ((c : ℤ) + 1) + 2 := by
    have hz := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at hz
    simp [Nat.ascFactorial] at hz
    linear_combination hz
  refine Set.Finite.of_finite_image (f := f) (PochhammerH3.curveX_finite.subset ?_) ?_
  · rintro _ ⟨⟨a,c⟩, ⟨ha,hc,h⟩, rfl⟩
    refine ⟨by change 3 ≤ (c : ℤ) + 1; omega, (2*(a : ℤ)+1), ?_⟩
    change (2 * (a : ℤ) + 1) ^ 2 = 4 * ((c : ℤ) + 1) ^ 3 - 4 * ((c : ℤ) + 1) + 9
    linear_combination 4 * hf a c ha h
  · rintro ⟨a,c⟩ ⟨ha,_,he⟩ ⟨b,d⟩ ⟨hb,_,he'⟩ H
    change (c : ℤ) + 1 = (d : ℤ) + 1 at H
    have hc : c = d := by omega
    subst d
    have h₁ := hf a c ha he
    have h₂ := hf b c hb he'
    have hp : ((a : ℤ) - b) * ((a : ℤ) + b + 1) = 0 := by
      linear_combination h₁ - h₂
    have heq := (mul_eq_zero.mp hp).resolve_right (by omega)
    congr
    omega

end
end
