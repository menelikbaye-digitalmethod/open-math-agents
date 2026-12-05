import OMAStatements.S_mo_483772

open MvPolynomial
open scoped Polynomial

private noncomputable def specialize (i : Fin 4) : ℚ[X] :=
  if i = 0 then Polynomial.X else 1

private theorem specialize_degree (p : MvPolynomial (Fin 4) ℚ) :
    (aeval specialize p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [aeval_monomial, Polynomial.algebraMap_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_totalDegree hm)
  by_cases hi : i = 0 <;> simp [specialize, hi]

private theorem irreducible_from_specialization (p : MvPolynomial (Fin 4) ℚ)
    (hp : Irreducible (aeval specialize p)) (hdeg : (aeval specialize p).natDegree = p.totalDegree) :
    Irreducible p := by
  have hp0 : p ≠ 0 := fun he => hp.ne_zero (by rw [he, map_zero])
  refine ⟨fun hu => hp.not_isUnit (hu.map (aeval specialize)), ?_⟩
  intro a b he
  have hab : a ≠ 0 ∧ b ≠ 0 := by
    rw [he, mul_ne_zero_iff] at hp0
    exact hp0
  have hmap := congrArg (aeval specialize) he
  rw [map_mul] at hmap
  have hn := Polynomial.natDegree_mul
    (show aeval specialize a ≠ 0 from fun hz => hp.ne_zero (by rw [hmap, hz, zero_mul]))
    (show aeval specialize b ≠ 0 from fun hz => hp.ne_zero (by rw [hmap, hz, mul_zero]))
  have hd := specialize_degree a
  have hd' := specialize_degree b
  rw [he, totalDegree_mul_of_isDomain hab.1 hab.2] at hdeg
  rw [map_mul, hn] at hdeg
  have constant_isUnit : ∀ (q : MvPolynomial (Fin 4) ℚ), q ≠ 0 → q.totalDegree = 0 → IsUnit q := by
    intro q hq hqdeg
    have hc := totalDegree_eq_zero_iff_eq_C.mp hqdeg
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr fun hz => hq (by rw [hc, hz, map_zero])).map C
  rcases hp.isUnit_or_isUnit hmap with hu | hu
  · exact Or.inl (constant_isUnit a hab.1 (by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega))
  · exact Or.inr (constant_isUnit b hab.2 (by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega))

private theorem sextic_irreducible : Irreducible (Polynomial.X ^ 6 + Polynomial.C (2 : ℚ)) := by
  let p : ℤ[X] := Polynomial.X ^ 6 + Polynomial.C 2
  have hm : p.Monic := Polynomial.leadingCoeff_X_pow_add_C (by decide)
  have hd : p.natDegree = 6 := Polynomial.natDegree_X_pow_add_C
  have hp : Irreducible p := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    · exact (Ideal.span_singleton_prime (by decide)).mpr (by norm_num)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      have hn' : n < 6 := by rwa [Polynomial.degree_eq_natDegree hm.ne_zero, hd, Nat.cast_lt] at hn
      change (Polynomial.X ^ 6 + Polynomial.C (2 : ℤ)).coeff n ∈ Ideal.span {(2 : ℤ)}
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Ideal.mem_span_singleton]
      simp [ne_of_lt hn']
      split <;> decide
    · rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
      decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [p, Polynomial.coeff_X_pow]
    · exact hm.isPrimitive
  change Irreducible (Polynomial.X ^ 6 + (2 : ℚ[X]))
  simpa [p] using hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp hp

private theorem sextic_splits :
    ∃ L : Fin 6 → MvPolynomial (Fin 4) (AlgebraicClosure ℚ),
      (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ c : AlgebraicClosure ℚ, L i ≠ C c * L j) ∧
      C 432 * (X 0 ^ 6 + C 2 * X 1 ^ 6) = ∏ i, L i := by
  classical
  let K := AlgebraicClosure ℚ
  let p : K[X] := Polynomial.X ^ 6 - Polynomial.C (-2)
  have hs := IsAlgClosed.splits p
  have hsep : p.Separable :=
    Polynomial.separable_X_pow_sub_C (-2 : K) (n := 6) (by norm_num) (by norm_num)
  have hnd : p.roots.Nodup := Polynomial.nodup_roots hsep
  let s := p.roots.toFinset
  have hcard : s.card = 6 := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C
  let e : Fin 6 ≃ s := (Finset.equivFinOfCardEq hcard).symm
  have hprod : p = ∏ z ∈ s, (Polynomial.X - Polynomial.C z) := by
    rw [hs.eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C _ (by decide))]
    change (p.roots.map _).prod = (p.roots.dedup.map _).prod
    rw [Multiset.dedup_eq_self.mpr hnd]
  have hsum : ∑ _ ∈ s, (1 : ℕ) = 6 := by simp [hcard]
  have hhom : p.homogenize 6 = ∏ z ∈ s, ((X 0 - C z * X 1) : MvPolynomial (Fin 2) K) := by
    rw [← hsum, hprod, Polynomial.homogenize_finsetProd (n := fun _ => 1)]
    · simp [Polynomial.homogenize_sub, Polynomial.homogenize_X (by decide : (1 : ℕ) ≠ 0)]
    · intro z hz
      simp
  let cast : Fin 2 → Fin 4 := fun i => Fin.castLE (by decide) i
  have hp' : (X 0 ^ 6 + C 2 * X 1 ^ 6 : MvPolynomial (Fin 4) K) =
      ∏ z ∈ s, (X 0 - C z * X 1) := by
    have hh := congrArg (rename cast) hhom
    simp [p, Polynomial.homogenize_X_pow (by decide : 6 ≤ 6), cast] at hh
    exact hh
  obtain ⟨scale, hscale⟩ := IsAlgClosed.exists_pow_nat_eq (432 : K) (n := 6) (by decide)
  have hscale0 : scale ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hscale
    norm_num at hscale
  let L : Fin 6 → MvPolynomial (Fin 4) K := fun i => C scale * (X 0 - C (e i : K) * X 1)
  have hEval (i : Fin 6) (z : K) : eval ![z, 1, 0, 0] (L i) = scale * (z - (e i : K)) := by
    simp [L]
  have hnonzero (i : Fin 6) : L i ≠ 0 := by
    intro hi
    have hh := hEval i ((e i : K) + 1)
    rw [hi, map_zero, add_sub_cancel_left, mul_one] at hh
    exact hscale0 hh.symm
  refine ⟨L, fun i => ⟨?_, hnonzero i⟩, ?_, ?_⟩
  · exact (((isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul _)).C_mul _)
  · intro i j hij c heq
    have hc : c ≠ 0 := fun hz => hnonzero i (by rw [heq, hz, map_zero, zero_mul])
    have hdiff : (e i : K) ≠ (e j : K) := fun hz => hij (e.injective (Subtype.ext hz))
    have hv := congrArg (eval ![(e i : K), 1, 0, 0]) heq
    rw [hEval, sub_self, mul_zero, map_mul, eval_C, hEval] at hv
    exact (mul_ne_zero hc (mul_ne_zero hscale0 (sub_ne_zero.mpr hdiff))) hv.symm
  · simp only [L, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow, hscale]
    congr 1
    rw [hp', ← Finset.prod_finset_coe]
    exact (e.prod_comp fun i : s => (X 0 - C (i : K) * X 1 : MvPolynomial (Fin 4) K)).symm

theorem OMA.solution : type_of% @OMA.S_mo_483772.main := by
  let A : MvPolynomial (Fin 4) ℚ := C 6 * X 1 ^ 2
  let B : MvPolynomial (Fin 4) ℚ := C 4 * X 0 ^ 3
  let D := 4 * A ^ 3 + 27 * B ^ 2
  have hD : D = C 432 * (X 0 ^ 6 + C 2 * X 1 ^ 6) := by
    simp only [D, A, B, map_ofNat]
    ring
  have hA : A.IsHomogeneous 2 := ((isHomogeneous_X ℚ 1).pow 2).C_mul 6
  have hB : B.IsHomogeneous 3 := ((isHomogeneous_X ℚ 0).pow 3).C_mul 4
  have hspec : aeval specialize D = Polynomial.C 432 * (Polynomial.X ^ 6 + Polynomial.C 2) := by
    simp [hD, specialize]
  have hi : Irreducible (aeval specialize D) := by
    rw [hspec]
    have hu : IsUnit (Polynomial.C (432 : ℚ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (432 : ℚ) ≠ 0)).map Polynomial.C
    exact (irreducible_isUnit_mul hu).2 sextic_irreducible
  have hd : (aeval specialize D).natDegree = 6 := by
    rw [hspec, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow_add_C]
  have hh : (X 0 ^ 6 + C 2 * X 1 ^ 6 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 6 :=
    ((isHomogeneous_X ℚ 0).pow 6).add (((isHomogeneous_X ℚ 1).pow 6).C_mul _)
  have hdeg : D.totalDegree ≤ 6 := by rw [hD]; exact (hh.C_mul _).totalDegree_le
  refine ⟨A, B, ?_, ?_, hA, hB, irreducible_from_specialization D hi ?_, ?_⟩
  · exact mul_ne_zero (by simp) (pow_ne_zero _ (X_ne_zero _))
  · exact mul_ne_zero (by simp) (pow_ne_zero _ (X_ne_zero _))
  · have := specialize_degree D
    omega
  · rw [show 4 * A ^ 3 + 27 * B ^ 2 = D from rfl, hD]
    simpa using sextic_splits
