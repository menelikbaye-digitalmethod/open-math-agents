import OMAStatements.S_mo_428874

open OMA.S_mo_428874
open scoped Topology

namespace MO428874

noncomputable section

/-! ### Section 1: Elementary symmetric polynomials and Vieta's bijection -/

private lemma esymmVec_eq_multiset {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    esymmVec v i = (Finset.univ.val.map v).esymm (i.val + 1) :=
  MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin (n + 1)) ℂ (i.val + 1) v

private lemma esymmVec_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → ℂ) :
    esymmVec (fun i => v (σ⁻¹ i)) = esymmVec v := by
  ext i
  change MvPolynomial.aeval (v ∘ (σ⁻¹ : Equiv.Perm (Fin (n + 1))))
      (MvPolynomial.esymm (Fin (n + 1)) ℂ (i.val + 1)) =
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin (n + 1)) ℂ (i.val + 1))
  rw [← MvPolynomial.aeval_rename]
  congr 1
  exact MvPolynomial.esymm_isSymmetric (Fin (n + 1)) ℂ (i.val + 1) σ⁻¹

private lemma esymmVec_smul {n : ℕ} (c : ℂ) (v : Fin (n + 1) → ℂ) :
    esymmVec (c • v) = wsmul c (esymmVec v) := by
  ext i
  simp only [esymmVec, wsmul, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

private lemma esymmVec_zero {n : ℕ} : esymmVec (0 : Fin (n + 1) → ℂ) = 0 := by
  ext i
  simp only [esymmVec, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hcard : t.card = i.val + 1 := (Finset.mem_powersetCard.mp ht).2
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨j, hj⟩
  exact Finset.prod_eq_zero hj rfl

private def polyOfRoots {n : ℕ} (v : Fin (n + 1) → ℂ) : Polynomial ℂ :=
  ((Finset.univ.val.map v).map fun r => Polynomial.X - Polynomial.C r).prod

private lemma polyOfRoots_roots {n : ℕ} (v : Fin (n + 1) → ℂ) :
    (polyOfRoots v).roots = Finset.univ.val.map v :=
  Polynomial.roots_multiset_prod_X_sub_C _

private lemma polyOfRoots_coeff {n : ℕ} (v : Fin (n + 1) → ℂ) :
    (polyOfRoots v).coeff (n + 1) = 1 ∧
    (∀ i : Fin (n + 1), (polyOfRoots v).coeff (n - i.val) = (-1) ^ (i.val + 1) * esymmVec v i) ∧
    (∀ k : ℕ, n + 1 < k → (polyOfRoots v).coeff k = 0) := by
  have hcard : Multiset.card (Finset.univ.val.map v) = n + 1 := by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map v) (k := n + 1) (by omega)
    have hes0 : (Finset.univ.val.map v).esymm 0 = 1 := by simp [Multiset.esymm]
    rw [hcard, Nat.sub_self, pow_zero, one_mul, hes0] at h
    exact h
  · intro i
    have hle : n - i.val ≤ Multiset.card (Finset.univ.val.map v) := by omega
    have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map v) hle
    have hsub : n + 1 - (n - i.val) = i.val + 1 := by omega
    rw [hcard, hsub, ← esymmVec_eq_multiset] at h
    exact h
  · intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg : (polyOfRoots v).natDegree ≤ n + 1 := by
      have h1 : (polyOfRoots v).natDegree =
          ((Finset.univ.val.map v).map fun r => (Polynomial.X - Polynomial.C r : Polynomial ℂ)).card := by
        rw [polyOfRoots, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
        simp
      rw [h1, Multiset.card_map, hcard]
    omega

private lemma polyOfRoots_eq_iff {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    polyOfRoots u = polyOfRoots v ↔ esymmVec u = esymmVec v := by
  constructor
  · intro h
    ext i
    have h1 := (polyOfRoots_coeff u).2.1 i
    have h2 := (polyOfRoots_coeff v).2.1 i
    rw [h] at h1
    have heq : (-1 : ℂ) ^ (i.val + 1) * esymmVec u i = (-1 : ℂ) ^ (i.val + 1) * esymmVec v i :=
      h1.symm.trans h2
    have hne : (-1 : ℂ) ^ (i.val + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne heq
  · intro h
    ext k
    rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
    · let i : Fin (n + 1) := ⟨n - k, by omega⟩
      have hk : n - i.val = k := by simp [i]; omega
      rw [← hk, (polyOfRoots_coeff u).2.1 i, (polyOfRoots_coeff v).2.1 i, h]
    · rw [(polyOfRoots_coeff u).1, (polyOfRoots_coeff v).1]
    · rw [(polyOfRoots_coeff u).2.2 k hgt, (polyOfRoots_coeff v).2.2 k hgt]

private lemma esymmVec_ne_zero {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    esymmVec v ≠ 0 := by
  intro h0
  have hP : polyOfRoots v = polyOfRoots (0 : Fin (n + 1) → ℂ) :=
    (polyOfRoots_eq_iff v 0).mpr (h0.trans esymmVec_zero.symm)
  have hroots : Finset.univ.val.map v = Finset.univ.val.map (0 : Fin (n + 1) → ℂ) := by
    rw [← polyOfRoots_roots v, ← polyOfRoots_roots 0, hP]
  apply hv
  ext j
  have hmem : v j ∈ Finset.univ.val.map (0 : Fin (n + 1) → ℂ) := by
    rw [← hroots]
    exact Multiset.mem_map_of_mem v (Finset.mem_univ j)
  rcases Multiset.mem_map.mp hmem with ⟨_, _, hxj⟩
  exact hxj.symm

private lemma exists_perm_of_map_eq {n : ℕ} (u v : Fin (n + 1) → ℂ)
    (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, v (σ⁻¹ i) = u i := by
  classical
  have hcard : ∀ c : ℂ, Fintype.card { i : Fin (n + 1) // u i = c } =
      Fintype.card { i : Fin (n + 1) // v i = c } := by
    intro c
    have hu : Fintype.card { i : Fin (n + 1) // u i = c } =
        Multiset.count c (Finset.univ.val.map u) := by
      rw [Fintype.card_subtype, Finset.card_def, Multiset.count_map]
      congr 1
      ext i
      simp [eq_comm]
    have hv : Fintype.card { i : Fin (n + 1) // v i = c } =
        Multiset.count c (Finset.univ.val.map v) := by
      rw [Fintype.card_subtype, Finset.card_def, Multiset.count_map]
      congr 1
      ext i
      simp [eq_comm]
    rw [hu, hv, h]
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    (Equiv.sigmaFiberEquiv u).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (hcard c)).trans
        (Equiv.sigmaFiberEquiv v))
  refine ⟨e.symm, fun i => ?_⟩
  change v (e i) = u i
  have hsymm : (Equiv.sigmaFiberEquiv u).symm i = ⟨u i, ⟨i, rfl⟩⟩ := rfl
  simp only [e, Equiv.trans_apply, hsymm, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (Fintype.equivOfCardEq (hcard (u i)) ⟨i, rfl⟩).2

private lemma esymmVec_surjective {n : ℕ} (w : Fin (n + 1) → ℂ) :
    ∃ v : Fin (n + 1) → ℂ, esymmVec v = w := by
  let S : Polynomial ℂ :=
    ∑ i : Fin (n + 1), Polynomial.C ((-1 : ℂ) ^ (i.val + 1) * w i) * Polynomial.X ^ (n - i.val)
  let Q : Polynomial ℂ := Polynomial.X ^ (n + 1) + S
  have hsum_deg_le : S.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    have h1 := Polynomial.natDegree_C_mul_X_pow_le ((-1 : ℂ) ^ (i.val + 1) * w i) (n - i.val)
    omega
  have hsum_deg : S.natDegree < n + 1 := Nat.lt_succ_of_le hsum_deg_le
  have hQ_deg : Q.natDegree = n + 1 := by
    have hX : (Polynomial.X ^ (n + 1) : Polynomial ℂ).natDegree = n + 1 :=
      Polynomial.natDegree_X_pow (n + 1)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hX]; exact hsum_deg), hX]
  have hQ_monic : Q.Monic := by
    have hX : (Polynomial.X ^ (n + 1) : Polynomial ℂ).Monic := Polynomial.monic_X_pow (n + 1)
    have hdeg_lt : S.degree < (Polynomial.X ^ (n + 1) : Polynomial ℂ).degree := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [Polynomial.degree_X_pow]
      exact_mod_cast hsum_deg
    exact hX.add_of_left hdeg_lt
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hcard_roots : Q.roots.card = n + 1 := by
    rw [Polynomial.splits_iff_card_roots.mp hQ_splits, hQ_deg]
  let L : List ℂ := Q.roots.toList
  have hL_len : L.length = n + 1 := by
    rw [Multiset.length_toList, hcard_roots]
  let v : Fin (n + 1) → ℂ := fun i => L[i.val]'(by omega)
  have hmap_v : Finset.univ.val.map v = Q.roots := by
    have hfin : (Finset.univ : Finset (Fin (n + 1))).val = (List.finRange (n + 1) : Multiset _) :=
      rfl
    have hlist : (List.finRange (n + 1)).map v = L := by
      apply List.ext_getElem (by simp [hL_len])
      intro k hk1 hk2
      simp [v]
    rw [hfin, Multiset.map_coe, hlist, Multiset.coe_toList]
  refine ⟨v, funext fun i => ?_⟩
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hQ_splits (k := n - i.val) (by omega)
  rw [hQ_monic.leadingCoeff, one_mul, hQ_deg, ← hmap_v] at hvieta
  have hsub : n + 1 - (n - i.val) = i.val + 1 := by omega
  rw [hsub, ← esymmVec_eq_multiset] at hvieta
  have hQ_coeff : Q.coeff (n - i.val) = (-1 : ℂ) ^ (i.val + 1) * w i := by
    simp only [Q, S, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    have hneq : n - i.val ≠ n + 1 := by omega
    rw [if_neg hneq, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro heq
      apply hji
      ext
      omega
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heq : (-1 : ℂ) ^ (i.val + 1) * esymmVec v i = (-1 : ℂ) ^ (i.val + 1) * w i :=
    hvieta.symm.trans hQ_coeff
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heq

/-! ### Section 2: Compactness, Hausdorffness, and Homeomorphism -/

private lemma compactSpace_projSpace (n : ℕ) : CompactSpace (ProjSpace n) := by
  refine ⟨?_⟩
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere (0 : Fin (n + 1) → ℂ) 1
  let f : S → ProjSpace n := fun u =>
    Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ))
      ⟨u.1, fun h0 => by
        have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1⟩
  have hf_cont : Continuous f :=
    continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hrange : Set.range f = Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine Quotient.inductionOn' x fun v => ?_
    have hnorm : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr v.2
    let c : ℂˣ := Units.mk0 ((‖v.1‖⁻¹ : ℝ) : ℂ) (by exact_mod_cast inv_ne_zero hnorm)
    have hmem : (c : ℂ) • v.1 ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, Units.val_mk0,
        Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ hnorm
    refine ⟨⟨(c : ℂ) • v.1, hmem⟩, ?_⟩
    apply Quotient.sound
    exact ⟨c, rfl⟩
  rw [← hrange]
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact isCompact_range hf_cont

private lemma compactSpace_projSymQuot (n : ℕ) : CompactSpace (ProjSymQuot n) := by
  have : CompactSpace (ProjSpace n) := compactSpace_projSpace n
  exact Quotient.compactSpace

private def weightedDegree (n : ℕ) : ℕ := (n + 1).factorial

private def weightedExp (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  weightedDegree n / (i.val + 1)

private lemma weightedExp_mul (n : ℕ) (i : Fin (n + 1)) :
    (i.val + 1) * weightedExp n i = weightedDegree n :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos i.val) i.isLt)

private lemma weightedDegree_pos (n : ℕ) : 0 < weightedDegree n :=
  Nat.factorial_pos (n + 1)

private def wnorm {n : ℕ} (w : Fin (n + 1) → ℂ) : ℝ :=
  ∑ i : Fin (n + 1), ‖w i‖ ^ weightedExp n i

private lemma continuous_wnorm (n : ℕ) : Continuous (wnorm (n := n)) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow (weightedExp n i)

private lemma wnorm_pos {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : 0 < wnorm w := by
  have hex : ∃ i : Fin (n + 1), w i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ => pow_nonneg (norm_nonneg _) _) ?_
  exact ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) _⟩

private lemma wnorm_wsmul {n : ℕ} (c : ℂ) (w : Fin (n + 1) → ℂ) :
    wnorm (wsmul c w) = ‖c‖ ^ weightedDegree n * wnorm w := by
  simp only [wnorm, wsmul, norm_mul, norm_pow, mul_pow, ← pow_mul, weightedExp_mul,
    Finset.mul_sum]

private lemma wsmul_wsmul {n : ℕ} (c₁ c₂ : ℂ) (w : Fin (n + 1) → ℂ) :
    wsmul c₁ (wsmul c₂ w) = wsmul (c₁ * c₂) w := by
  ext i
  simp only [wsmul, mul_pow, mul_assoc]

private lemma wsmul_one {n : ℕ} (w : Fin (n + 1) → ℂ) : wsmul 1 w = w := by
  ext i
  simp [wsmul]

private lemma isometry_wsmul_of_norm_one {n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Isometry (wsmul (n := n) ζ) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  have hζnn : ‖ζ‖₊ = 1 := NNReal.eq hζ
  simp [wsmul, ← mul_sub, hζnn]

private def normW {n : ℕ} (w : { v : Fin (n + 1) → ℂ // v ≠ 0 }) : Fin (n + 1) → ℂ :=
  wsmul (((wnorm w.1) ^ (-(1 / (weightedDegree n : ℝ))) : ℝ) : ℂ) w.1

private lemma continuous_normW (n : ℕ) : Continuous (normW (n := n)) := by
  refine continuous_pi fun i => Continuous.mul ?_ ((continuous_apply i).comp continuous_subtype_val)
  refine (Complex.continuous_ofReal.comp ?_).pow (i.val + 1)
  refine ((continuous_wnorm n).comp continuous_subtype_val).rpow_const fun w => ?_
  exact Or.inl (ne_of_gt (wnorm_pos w.2))

private lemma normW_wsmul {n : ℕ} (c : ℂˣ) (w : { v : Fin (n + 1) → ℂ // v ≠ 0 })
    (hcw : wsmul (c : ℂ) w.1 ≠ 0) :
    normW ⟨wsmul (c : ℂ) w.1, hcw⟩ = wsmul ((c : ℂ) / (‖(c : ℂ)‖ : ℂ)) (normW w) := by
  have hDpos : (weightedDegree n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (weightedDegree_pos n))
  have hwpos : 0 < wnorm w.1 := wnorm_pos w.2
  have hrpow :
      (wnorm (wsmul (c : ℂ) w.1)) ^ (-(1 / (weightedDegree n : ℝ))) =
        ‖(c : ℂ)‖⁻¹ * (wnorm w.1) ^ (-(1 / (weightedDegree n : ℝ))) := by
    rw [wnorm_wsmul, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (le_of_lt hwpos)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have hexp : (weightedDegree n : ℝ) * -(1 / (weightedDegree n : ℝ)) = -1 := by
      field_simp [hDpos]
    rw [hexp, Real.rpow_neg_one]
  simp only [normW, hrpow, wsmul_wsmul]
  congr 1
  push_cast
  rw [div_eq_mul_inv]
  ring

private lemma t2Space_weightedProj (n : ℕ) : T2Space (WeightedProj n) := by
  refine ⟨fun x y hxy => ?_⟩
  rcases Quotient.exists_rep x with ⟨u, rfl⟩
  rcases Quotient.exists_rep y with ⟨v, rfl⟩
  let O : Set (Fin (n + 1) → ℂ) :=
    Set.range (fun z : Circle => wsmul (z : ℂ) (normW u))
  have hO_cont : Continuous (fun z : Circle => wsmul (z : ℂ) (normW u)) :=
    continuous_pi fun i =>
      ((continuous_subtype_val.pow (i.val + 1)).mul continuous_const)
  have hO_closed : IsClosed O := (isCompact_range hO_cont).isClosed
  have hO_nonempty : O.Nonempty := ⟨normW u, 1, by simp [wsmul_one]⟩
  let f : { w : Fin (n + 1) → ℂ // w ≠ 0 } → ℝ := fun w => Metric.infDist (normW w) O
  have hf_inv : ∀ a b : { w : Fin (n + 1) → ℂ // w ≠ 0 },
      weightedProjSetoid n a b → f a = f b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have ha_eq : (⟨a, ha⟩ : { w : Fin (n + 1) → ℂ // w ≠ 0 }) =
        ⟨wsmul (c : ℂ) b, hc.symm ▸ ha⟩ := Subtype.ext hc.symm
    dsimp only [f]
    rw [ha_eq, normW_wsmul c ⟨b, hb⟩]
    let ζ : ℂ := (c : ℂ) / (‖(c : ℂ)‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.mpr c.ne_zero)
    let ζc : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ_norm⟩
    have hO_img : wsmul ζ '' O = O := by
      ext p
      simp only [Set.mem_image, O, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨ζc * z, ?_⟩
        rw [wsmul_wsmul]
        rfl
      · rintro ⟨z, rfl⟩
        refine ⟨wsmul ((ζc⁻¹ * z : Circle) : ℂ) (normW u), ⟨ζc⁻¹ * z, rfl⟩, ?_⟩
        rw [wsmul_wsmul]
        have hmul : ζ * ((ζc⁻¹ * z : Circle) : ℂ) = (z : ℂ) := by
          have h1 : (ζc : ℂ) * ((ζc⁻¹ * z : Circle) : ℂ) = ((ζc * (ζc⁻¹ * z) : Circle) : ℂ) := rfl
          change (ζc : ℂ) * ((ζc⁻¹ * z : Circle) : ℂ) = (z : ℂ)
          rw [h1, mul_inv_cancel_left]
        rw [hmul]
    calc
      Metric.infDist (wsmul ζ (normW ⟨b, hb⟩)) O
          = Metric.infDist (wsmul ζ (normW ⟨b, hb⟩)) (wsmul ζ '' O) := by rw [hO_img]
      _ = Metric.infDist (normW ⟨b, hb⟩) O :=
          Metric.infDist_image (isometry_wsmul_of_norm_one hζ_norm)
  let F : WeightedProj n → ℝ := Quotient.lift f hf_inv
  have hF_cont : Continuous F :=
    ((Metric.continuous_infDist_pt O).comp (continuous_normW n)).quotient_lift hf_inv
  have hFu : F (Quotient.mk (weightedProjSetoid n) u) = 0 := by
    change Metric.infDist (normW u) O = 0
    exact Metric.infDist_zero_of_mem ⟨1, by simp [wsmul_one]⟩
  have hv_notMem : normW v ∉ O := by
    rintro ⟨z, hz⟩
    apply hxy
    apply Quotient.sound
    let rv : ℝ := (wnorm v.1) ^ (-(1 / (weightedDegree n : ℝ)))
    let ru : ℝ := (wnorm u.1) ^ (-(1 / (weightedDegree n : ℝ)))
    have hrv_ne : (rv : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.rpow_pos_of_pos (wnorm_pos v.2) _)
    have hru_ne : (ru : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.rpow_pos_of_pos (wnorm_pos u.2) _)
    have hz_ne : (z : ℂ) ≠ 0 := by
      intro h0
      have h1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    let cval : ℂ := ((z : ℂ) * (ru : ℂ))⁻¹ * (rv : ℂ)
    have hc_ne : cval ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero hz_ne hru_ne)) hrv_ne
    refine ⟨Units.mk0 cval hc_ne, ?_⟩
    have h1 : wsmul (rv : ℂ) v.1 = wsmul ((z : ℂ) * (ru : ℂ)) u.1 := by
      simpa [normW, rv, ru, wsmul_wsmul] using hz.symm
    have h2 := congrArg (wsmul (((z : ℂ) * (ru : ℂ))⁻¹)) h1
    simp only [wsmul_wsmul] at h2
    rw [inv_mul_cancel₀ (mul_ne_zero hz_ne hru_ne), wsmul_one] at h2
    exact h2
  have hFv_pos : 0 < F (Quotient.mk (weightedProjSetoid n) v) :=
    (hO_closed.notMem_iff_infDist_pos hO_nonempty).mp hv_notMem
  have hFne : F (Quotient.mk (weightedProjSetoid n) u) ≠ F (Quotient.mk (weightedProjSetoid n) v) := by
    rw [hFu]; exact ne_of_lt hFv_pos
  rcases t2_separation hFne with ⟨U, V, hU, hV, huU, hvV, hdisj⟩
  exact ⟨F ⁻¹' U, F ⁻¹' V, hU.preimage hF_cont, hV.preimage hF_cont, huU, hvV,
    hdisj.preimage F⟩

private lemma continuous_esymmVec (n : ℕ) : Continuous (esymmVec (n := n)) := by
  refine continuous_pi fun i => ?_
  have hfun : (fun v : Fin (n + 1) → ℂ => esymmVec v i) =
      fun v => ∑ t ∈ Finset.powersetCard (i.val + 1) Finset.univ, ∏ j ∈ t, v j := by
    ext v
    simp [esymmVec, MvPolynomial.esymm]
  rw [hfun]
  exact continuous_finsetSum _ fun t _ =>
    continuous_finsetProd _ fun j _ => continuous_apply j

private def esymmProjMap (n : ℕ) : ProjSpace n → WeightedProj n :=
  Quotient.lift
    (fun v => toWeightedProj ⟨esymmVec v.1, esymmVec_ne_zero v.2⟩)
    (by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨c, hc⟩
      apply Quotient.sound
      refine ⟨c, ?_⟩
      have hcu : (c : ℂ) • v = u := hc
      change wsmul (c : ℂ) (esymmVec v) = esymmVec u
      rw [← hcu, esymmVec_smul])

private def esymmQuotMap (n : ℕ) : ProjSymQuot n → WeightedProj n :=
  Quotient.lift (esymmProjMap n)
    (by
      intro x y ⟨σ, hσ⟩
      rw [← hσ]
      refine Quotient.inductionOn' y fun v => ?_
      change toWeightedProj ⟨esymmVec (fun i => v.1 (σ⁻¹ i)), _⟩ =
        toWeightedProj ⟨esymmVec v.1, _⟩
      congr 1
      exact Subtype.ext (esymmVec_perm σ v.1))

private lemma continuous_esymmQuotMap (n : ℕ) : Continuous (esymmQuotMap n) := by
  refine Continuous.quotient_lift ?_ _
  refine Continuous.quotient_lift ?_ _
  exact continuous_quotient_mk'.comp (((continuous_esymmVec n).comp continuous_subtype_val).subtype_mk _)

private lemma bijective_esymmQuotMap (n : ℕ) : Function.Bijective (esymmQuotMap n) := by
  constructor
  · intro x y hxy
    rcases Quotient.exists_rep x with ⟨px, rfl⟩
    rcases Quotient.exists_rep y with ⟨py, rfl⟩
    rcases Quotient.exists_rep px with ⟨u, rfl⟩
    rcases Quotient.exists_rep py with ⟨v, rfl⟩
    have hrel : weightedProjSetoid n
        ⟨esymmVec u.1, esymmVec_ne_zero u.2⟩
        ⟨esymmVec v.1, esymmVec_ne_zero v.2⟩ := Quotient.exact hxy
    rcases hrel with ⟨c, hc⟩
    have heq_esymm : esymmVec ((c : ℂ) • v.1) = esymmVec u.1 := by
      rw [esymmVec_smul, hc]
    have hpoly : polyOfRoots ((c : ℂ) • v.1) = polyOfRoots u.1 :=
      (polyOfRoots_eq_iff _ _).mpr heq_esymm
    have hroots : Finset.univ.val.map ((c : ℂ) • v.1) = Finset.univ.val.map u.1 := by
      rw [← polyOfRoots_roots, ← polyOfRoots_roots, hpoly]
    rcases exists_perm_of_map_eq ((c : ℂ) • v.1) u.1 hroots with ⟨σ, hσ⟩
    apply Quotient.sound
    refine ⟨σ⁻¹, ?_⟩
    change Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ))
        ⟨fun i => v.1 (σ i), _⟩ =
      Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ)) u
    apply Quotient.sound
    refine ⟨c⁻¹, funext fun i => ?_⟩
    have hi : u.1 i = (c : ℂ) * v.1 (σ i) := by
      have h := hσ (σ i)
      have hinv : σ⁻¹ (σ i) = i := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [hinv] at h
      exact h
    change ((c⁻¹ : ℂˣ) : ℂ) * u.1 i = v.1 (σ i)
    rw [hi, ← mul_assoc, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_mul]
  · intro z
    rcases Quotient.exists_rep z with ⟨w, rfl⟩
    rcases esymmVec_surjective w.1 with ⟨v, hv⟩
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, esymmVec_zero] at hv
      exact w.2 hv.symm
    refine ⟨toProjSymQuot ⟨v, hv_ne⟩, ?_⟩
    change toWeightedProj ⟨esymmVec v, esymmVec_ne_zero hv_ne⟩ = toWeightedProj w
    congr 1
    exact Subtype.ext hv

private def esymmHomeomorph (n : ℕ) : ProjSymQuot n ≃ₜ WeightedProj n :=
  haveI := compactSpace_projSymQuot n
  haveI := t2Space_weightedProj n
  (continuous_esymmQuotMap n).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (esymmQuotMap n) (bijective_esymmQuotMap n))

/-! ### Section 3: Graded ring of invariants isomorphism -/

private lemma esymm_isHomogeneous (n k : ℕ) :
    (MvPolynomial.esymm (Fin (n + 1)) ℂ k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
  have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  have hprod : ∀ s : Finset (Fin (n + 1)),
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)).IsHomogeneous s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using MvPolynomial.isHomogeneous_one (σ := Fin (n + 1)) (R := ℂ)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have h := (MvPolynomial.isHomogeneous_X ℂ a).mul ih
      rwa [add_comm 1 s.card] at h
  simpa [hcard] using hprod t

private lemma esymmAlgEquiv_isHomogeneous {n d : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (hp : MvPolynomial.IsWeightedHomogeneous (fun i : Fin (n + 1) => i.val + 1) p d) :
    MvPolynomial.IsHomogeneous
      ((MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1)) p).val) d := by
  let w : Fin (n + 1) → ℕ := fun i => i.val + 1
  rw [p.as_sum]
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hws : Finsupp.weight w s = d := hp (MvPolynomial.mem_support_iff.mp hs)
  have hval :
      (MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1))
        (MvPolynomial.monomial s (MvPolynomial.coeff s p))).val =
      MvPolynomial.C (MvPolynomial.coeff s p) *
        ∏ i ∈ s.support, (MvPolynomial.esymm (Fin (n + 1)) ℂ (i.val + 1)) ^ (s i) := by
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply,
      MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  rw [hval]
  have hprod : ∀ t : Finset (Fin (n + 1)),
      (∏ i ∈ t, (MvPolynomial.esymm (Fin (n + 1)) ℂ (i.val + 1)) ^ (s i)).IsHomogeneous
        (∑ i ∈ t, (i.val + 1) * s i) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      simpa using MvPolynomial.isHomogeneous_one (σ := Fin (n + 1)) (R := ℂ)
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact ((esymm_isHomogeneous n (a.val + 1)).pow (s a)).mul ih
  have hdeg : ∑ i ∈ s.support, (i.val + 1) * s i = d := by
    rw [← hws, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, mul_comm]
  rw [← hdeg]
  exact (hprod s.support).C_mul _

private lemma isWeightedHomogeneous_iff_esymm_isHomogeneous (n d : ℕ)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.IsWeightedHomogeneous (fun i : Fin (n + 1) => i.val + 1) p d ↔
      MvPolynomial.IsHomogeneous
        ((MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1)) p).val) d := by
  let w : Fin (n + 1) → ℕ := fun i => i.val + 1
  let E := MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1))
  constructor
  · exact esymmAlgEquiv_isHomogeneous p
  · intro hq
    let N : ℕ := MvPolynomial.weightedTotalDegree w p + 1
    have hdecomp : ∑ j ∈ Finset.range N, MvPolynomial.weightedHomogeneousComponent w j p = p := by
      conv_rhs => rw [← MvPolynomial.sum_weightedHomogeneousComponent w p]
      symm
      refine finsum_eq_sum_of_support_subset
        (fun j : ℕ => MvPolynomial.weightedHomogeneousComponent w j p) fun m hm => ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      exact hm (MvPolynomial.weightedHomogeneousComponent_eq_zero (w := w) (φ := p) (n := m)
        (by omega))
    have hcomp_zero : ∀ k : ℕ, k ≠ d → MvPolynomial.weightedHomogeneousComponent w k p = 0 := by
      intro k hkd
      have heq : (E p).val =
          ∑ j ∈ Finset.range N,
            (E (MvPolynomial.weightedHomogeneousComponent w j p)).val := by
        conv_lhs => rw [← hdecomp]
        rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      by_cases hk : k ∈ Finset.range N
      · have hhom := congrArg (MvPolynomial.homogeneousComponent k) heq
        have hLHS : MvPolynomial.homogeneousComponent k (E p).val = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem hq, if_neg hkd]
        rw [hLHS, map_sum] at hhom
        have hRHS :
            ∑ j ∈ Finset.range N,
              MvPolynomial.homogeneousComponent k
                (E (MvPolynomial.weightedHomogeneousComponent w j p)).val =
            (E (MvPolynomial.weightedHomogeneousComponent w k p)).val := by
          rw [Finset.sum_eq_single k]
          · exact MvPolynomial.homogeneousComponent_eq_self
              (esymmAlgEquiv_isHomogeneous _
                (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p))
          · intro j _ hjk
            rw [MvPolynomial.homogeneousComponent_of_mem
              (esymmAlgEquiv_isHomogeneous _
                (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j p)),
              if_neg (Ne.symm hjk)]
          · intro hnot; exact absurd hk hnot
        rw [hRHS] at hhom
        have hE0 : E (MvPolynomial.weightedHomogeneousComponent w k p) = 0 :=
          Subtype.ext hhom.symm
        exact E.injective (hE0.trans (map_zero E).symm)
      · rw [Finset.mem_range, not_lt] at hk
        exact MvPolynomial.weightedHomogeneousComponent_eq_zero (w := w) (φ := p) (n := k)
          (by omega)
    have hp_eq : p = MvPolynomial.weightedHomogeneousComponent w d p := by
      by_cases hd : d ∈ Finset.range N
      · conv_lhs => rw [← hdecomp]
        rw [Finset.sum_eq_single d]
        · intro k _ hkd; exact hcomp_zero k hkd
        · intro hnot; exact absurd hd hnot
      · rw [Finset.mem_range, not_lt] at hd
        have hp0 : p = 0 := by
          rw [← hdecomp]
          refine Finset.sum_eq_zero fun k hk => hcomp_zero k ?_
          rw [Finset.mem_range] at hk
          omega
        rw [hp0, map_zero]
    rw [hp_eq]
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d p

/-! ### Section 4: Continuous algebraic torus action and dense open embedding -/

private lemma wsmul_ne_zero {n : ℕ} (c : ℂˣ) {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    wsmul (c : ℂ) w ≠ 0 := by
  intro h0
  apply hw
  ext i
  have hi := congrFun h0 i
  simp only [wsmul, Pi.zero_apply, mul_eq_zero] at hi
  exact hi.resolve_left (pow_ne_zero _ c.ne_zero)

private lemma isOpenMap_toWeightedProj (n : ℕ) : IsOpenMap (toWeightedProj (n := n)) := by
  intro U hU
  change IsOpen (toWeightedProj ⁻¹' (toWeightedProj '' U))
  let act (c : ℂˣ) : { v : Fin (n + 1) → ℂ // v ≠ 0 } ≃ₜ { v : Fin (n + 1) → ℂ // v ≠ 0 } :=
    { toFun := fun w => ⟨wsmul (c : ℂ) w.1, wsmul_ne_zero c w.2⟩
      invFun := fun w => ⟨wsmul ((c⁻¹ : ℂˣ) : ℂ) w.1, wsmul_ne_zero c⁻¹ w.2⟩
      left_inv := fun w => Subtype.ext (by
        change wsmul ((c⁻¹ : ℂˣ) : ℂ) (wsmul (c : ℂ) w.1) = w.1
        rw [wsmul_wsmul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, wsmul_one])
      right_inv := fun w => Subtype.ext (by
        change wsmul (c : ℂ) (wsmul ((c⁻¹ : ℂˣ) : ℂ) w.1) = w.1
        rw [wsmul_wsmul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, wsmul_one])
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val) }
  have hpre : toWeightedProj ⁻¹' (toWeightedProj '' U) = ⋃ c : ℂˣ, act c '' U := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, heq⟩
      rcases Quotient.exact heq with ⟨c, hc⟩
      refine ⟨c⁻¹, u, hu, Subtype.ext ?_⟩
      change wsmul ((c⁻¹ : ℂˣ) : ℂ) u.1 = w.1
      rw [← hc, wsmul_wsmul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, wsmul_one]
    · rintro ⟨c, u, hu, rfl⟩
      refine ⟨u, hu, Quotient.sound ?_⟩
      exact ⟨c⁻¹, by
        change wsmul ((c⁻¹ : ℂˣ) : ℂ) (wsmul (c : ℂ) u.1) = u.1
        rw [wsmul_wsmul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, wsmul_one]⟩
  rw [hpre]
  exact isOpen_iUnion fun c => (act c).isOpenMap U hU

private lemma isOpenQuotientMap_toWeightedProj (n : ℕ) :
    IsOpenQuotientMap (toWeightedProj (n := n)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_toWeightedProj n⟩

private lemma continuous_weightedTorusAction (n : ℕ) :
    Continuous (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : (Fin n → ℂˣ) → (Fin n → ℂˣ)) (toWeightedProj (n := n))) :=
    ⟨Function.surjective_id.prodMap Quotient.mk_surjective,
      continuous_id.prodMap continuous_quotient_mk',
      IsOpenMap.id.prodMap (isOpenMap_toWeightedProj n)⟩
  rw [← hq.continuous_comp_iff]
  have hcomp :
      (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) ∘
        Prod.map id (toWeightedProj (n := n)) =
      fun p : (Fin n → ℂˣ) × { v : Fin (n + 1) → ℂ // v ≠ 0 } =>
        toWeightedProj ⟨Fin.cons (p.2.1 0) (fun i => (p.1 i : ℂ) * p.2.1 i.succ),
          fun h => p.2.2 (funext fun j => Fin.cases (congrFun h 0) (fun i => by
            have hi := congrFun h i.succ
            simp only [Fin.cons_succ, Pi.zero_apply, mul_eq_zero] at hi
            exact hi.resolve_left (p.1 i).ne_zero) j)⟩ := rfl
  rw [hcomp]
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
  · change Continuous fun p : (Fin n → ℂˣ) × { v : Fin (n + 1) → ℂ // v ≠ 0 } => p.2.1 0
    exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  · change Continuous fun p : (Fin n → ℂˣ) × { v : Fin (n + 1) → ℂ // v ≠ 0 } =>
      (p.1 i : ℂ) * p.2.1 i.succ
    exact (Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_snd))

private lemma torusOrbit_properties (n : ℕ) :
    Topology.IsOpenEmbedding (fun t : Fin n → ℂˣ => t • weightedBasepoint n) ∧
    DenseRange (fun t : Fin n → ℂˣ => t • weightedBasepoint n) := by
  let f : (Fin n → ℂˣ) → WeightedProj n := fun t => t • weightedBasepoint n
  have hf_eq : ∀ t : Fin n → ℂˣ,
      f t = toWeightedProj ⟨Fin.cons 1 (fun i => (t i : ℂ)),
        fun h => one_ne_zero (congrFun h 0)⟩ := by
    intro t
    change toWeightedProj ⟨Fin.cons 1 (fun i => (t i : ℂ) * 1), _⟩ = _
    congr 1
    apply Subtype.ext
    ext j
    refine Fin.cases rfl (fun i => by simp) j
  have hf_cont : Continuous f :=
    (continuous_weightedTorusAction n).comp (continuous_id.prodMk continuous_const)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    rw [hf_eq, hf_eq] at h
    rcases Quotient.exact h with ⟨c, hc⟩
    have hc1 : (c : ℂ) = 1 := by
      have h0 := congrFun hc 0
      simpa [wsmul] using h0
    ext i
    have hi := congrFun hc i.succ
    simp only [wsmul, hc1, one_pow, one_mul, Fin.cons_succ] at hi
    exact hi.symm
  let U₀ : Set { v : Fin (n + 1) → ℂ // v ≠ 0 } := { w | ∀ i, w.1 i ≠ 0 }
  have hU₀_open : IsOpen U₀ := by
    have : U₀ = ⋂ i : Fin (n + 1), { w : { v : Fin (n + 1) → ℂ // v ≠ 0 } | w.1 i ≠ 0 } := by
      ext w; simp [U₀]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  let ψ : U₀ → (Fin n → ℂˣ) := fun w i =>
    Units.mk0 (w.1.1 i.succ / (w.1.1 0) ^ (i.val + 2))
      (div_ne_zero (w.2 i.succ) (pow_ne_zero _ (w.2 0)))
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun i => Units.continuous_iff.mpr ⟨?_, ?_⟩
    · have hnum : Continuous fun w : U₀ => w.1.1 i.succ :=
        (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
      have hden : Continuous fun w : U₀ => (w.1.1 0) ^ (i.val + 2) :=
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)).pow _
      exact hnum.div hden fun w => pow_ne_zero _ (w.2 0)
    · have hnum : Continuous fun w : U₀ => w.1.1 i.succ :=
        (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
      have hden : Continuous fun w : U₀ => (w.1.1 0) ^ (i.val + 2) :=
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)).pow _
      change Continuous fun w : U₀ => (w.1.1 i.succ / (w.1.1 0) ^ (i.val + 2))⁻¹
      exact (hnum.div hden fun w => pow_ne_zero _ (w.2 0)).inv₀
        fun w => div_ne_zero (w.2 i.succ) (pow_ne_zero _ (w.2 0))
  have hpre_img : ∀ V : Set (Fin n → ℂˣ),
      toWeightedProj ⁻¹' (f '' V) = (Subtype.val : U₀ → _) '' (ψ ⁻¹' V) := by
    intro V
    ext w
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨t, htV, hft⟩
      rw [hf_eq] at hft
      rcases Quotient.exact hft with ⟨c, hc⟩
      have hw0 : (c : ℂ) * w.1 0 = 1 := by
        have h0 := congrFun hc 0
        simpa [wsmul] using h0
      have hw_succ : ∀ i : Fin n, (c : ℂ) ^ (i.val + 2) * w.1 i.succ = (t i : ℂ) := by
        intro i
        have hi := congrFun hc i.succ
        simpa [wsmul] using hi
      have hwU : w ∈ U₀ := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · intro h0
          rw [h0, mul_zero] at hw0
          exact zero_ne_one hw0
        · intro h0
          have hi := hw_succ i
          rw [h0, mul_zero] at hi
          exact (t i).ne_zero hi.symm
      refine ⟨⟨w, hwU⟩, ?_, rfl⟩
      have hψt : ψ ⟨w, hwU⟩ = t := by
        ext i
        change w.1 i.succ / (w.1 0) ^ (i.val + 2) = (t i : ℂ)
        have h1 : (w.1 0) ^ (i.val + 2) * (t i : ℂ) = w.1 i.succ := by
          rw [← hw_succ i, ← mul_assoc, ← mul_pow, mul_comm (w.1 0) (c : ℂ), hw0, one_pow, one_mul]
        exact (div_eq_iff (pow_ne_zero _ (hwU 0))).mpr (by rw [mul_comm]; exact h1.symm)
      rwa [hψt]
    · rintro ⟨⟨u, huU⟩, hψV, rfl⟩
      refine ⟨ψ ⟨u, huU⟩, hψV, ?_⟩
      rw [hf_eq]
      apply Quotient.sound
      refine ⟨(Units.mk0 (u.1 0) (huU 0))⁻¹, funext fun j => Fin.cases ?_ (fun i => ?_) j⟩
      · simp only [wsmul, Fin.val_zero, zero_add, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0,
          Fin.cons_zero]
        exact inv_mul_cancel₀ (huU 0)
      · simp only [wsmul, Fin.cons_succ, Units.val_inv_eq_inv_val, Units.val_mk0, ψ]
        have hexp : i.succ.val + 1 = i.val + 2 := rfl
        rw [hexp, inv_pow, inv_mul_eq_div]
  have hf_open : IsOpenMap f := by
    intro V hV
    change IsOpen (toWeightedProj ⁻¹' (f '' V))
    rw [hpre_img V]
    exact hU₀_open.isOpenMap_subtype_val _ (hV.preimage hψ_cont)
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open, ?_⟩
  rw [DenseRange, ← (isOpenQuotientMap_toWeightedProj n).dense_preimage_iff]
  have hpre_range : toWeightedProj ⁻¹' Set.range f = U₀ := by
    rw [← Set.image_univ, hpre_img Set.univ]
    ext w
    simp
  rw [hpre_range]
  intro w
  rw [mem_closure_iff_seq_limit]
  let seq : ℕ → { v : Fin (n + 1) → ℂ // v ≠ 0 } := fun m =>
    ⟨fun i => if w.1 i = 0 then (((m + 1 : ℕ) : ℂ)⁻¹) else w.1 i,
      fun h0 => by
        have h := congrFun h0 0
        split_ifs at h with hz
        · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h
        · exact hz h⟩
  refine ⟨seq, fun m i => ?_, ?_⟩
  · dsimp only [seq]
    split_ifs with hz
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    · exact hz
  · rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    dsimp only [seq]
    split_ifs with hz
    · rw [hz]
      have hreal : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      have hfun : (Complex.ofReal ∘ fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) =
          fun m : ℕ => (((m + 1 : ℕ) : ℂ)⁻¹) := funext fun m => by simp
      rw [hfun] at hc
      simpa using hc
    · exact tendsto_const_nhds

/-! ### Section 5: Dimension `n = 1` (`ℙ¹(ℂ) / S₂ ≃ₜ ℙ¹(ℂ)`) -/

private lemma t2Space_projSpace (n : ℕ) : T2Space (ProjSpace n) := by
  refine ⟨fun x y hxy => ?_⟩
  rcases Quotient.exists_rep x with ⟨u, rfl⟩
  rcases Quotient.exists_rep y with ⟨v, rfl⟩
  let normP : { w : Fin (n + 1) → ℂ // w ≠ 0 } → (Fin (n + 1) → ℂ) :=
    fun w => (((‖w.1‖⁻¹ : ℝ) : ℂ) • w.1)
  have hnormP_cont : Continuous normP :=
    (Complex.continuous_ofReal.comp
      ((continuous_subtype_val.norm).inv₀ fun w => norm_ne_zero_iff.mpr w.2)).smul
      continuous_subtype_val
  let O : Set (Fin (n + 1) → ℂ) := Set.range (fun z : Circle => (z : ℂ) • normP u)
  have hO_cont : Continuous (fun z : Circle => (z : ℂ) • normP u) :=
    continuous_subtype_val.smul continuous_const
  have hO_closed : IsClosed O := (isCompact_range hO_cont).isClosed
  have hO_nonempty : O.Nonempty := ⟨normP u, 1, by simp⟩
  let f : { w : Fin (n + 1) → ℂ // w ≠ 0 } → ℝ := fun w => Metric.infDist (normP w) O
  have hf_inv : ∀ a b : { w : Fin (n + 1) → ℂ // w ≠ 0 },
      projectivizationSetoid ℂ (Fin (n + 1) → ℂ) a b → f a = f b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have hc_eq : (c : ℂ) • b = a := hc
    let ζ : ℂ := (c : ℂ) / (‖(c : ℂ)‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.mpr c.ne_zero)
    let ζc : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ_norm⟩
    have hnormP_ab : normP ⟨a, ha⟩ = ζ • normP ⟨b, hb⟩ := by
      simp only [normP, ← hc_eq, norm_smul, mul_inv, smul_smul, ζ]
      congr 1
      push_cast
      rw [div_eq_mul_inv]
      ring
    have hisom : Isometry (fun w : Fin (n + 1) → ℂ => ζ • w) := by
      refine Isometry.of_dist_eq fun p q => ?_
      simp [dist_eq_norm, ← smul_sub, norm_smul, hζ_norm]
    have hO_img : (fun w : Fin (n + 1) → ℂ => ζ • w) '' O = O := by
      ext p
      simp only [Set.mem_image, O, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨ζc * z, ?_⟩
        change ((ζc * z : Circle) : ℂ) • normP u = (ζc : ℂ) • (z : ℂ) • normP u
        rw [Circle.coe_mul, mul_smul]
      · rintro ⟨z, rfl⟩
        refine ⟨((ζc⁻¹ * z : Circle) : ℂ) • normP u, ⟨ζc⁻¹ * z, rfl⟩, ?_⟩
        rw [smul_smul]
        have hmul : ζ * ((ζc⁻¹ * z : Circle) : ℂ) = (z : ℂ) := by
          have h1 : (ζc : ℂ) * ((ζc⁻¹ * z : Circle) : ℂ) = ((ζc * (ζc⁻¹ * z) : Circle) : ℂ) := rfl
          change (ζc : ℂ) * ((ζc⁻¹ * z : Circle) : ℂ) = (z : ℂ)
          rw [h1, mul_inv_cancel_left]
        rw [hmul]
    dsimp only [f]
    rw [hnormP_ab]
    calc
      Metric.infDist (ζ • normP ⟨b, hb⟩) O
          = Metric.infDist (ζ • normP ⟨b, hb⟩) ((fun w => ζ • w) '' O) := by rw [hO_img]
      _ = Metric.infDist (normP ⟨b, hb⟩) O := Metric.infDist_image hisom
  let F : ProjSpace n → ℝ := Quotient.lift f hf_inv
  have hF_cont : Continuous F :=
    ((Metric.continuous_infDist_pt O).comp hnormP_cont).quotient_lift hf_inv
  have hFu : F (Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ)) u) = 0 := by
    change Metric.infDist (normP u) O = 0
    exact Metric.infDist_zero_of_mem ⟨1, by simp⟩
  have hv_notMem : normP v ∉ O := by
    rintro ⟨z, hz⟩
    apply hxy
    apply Quotient.sound
    have hz_ne : (z : ℂ) ≠ 0 := by
      intro h0
      have h1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hnu : (‖u.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr u.2
    have hnv : (‖v.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr v.2
    let cval : ℂ := ((z : ℂ) * ((‖u.1‖⁻¹ : ℝ) : ℂ))⁻¹ * ((‖v.1‖⁻¹ : ℝ) : ℂ)
    have hc_ne : cval ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero (mul_ne_zero hz_ne ?_)) ?_
      · push_cast; exact inv_ne_zero hnu
      · push_cast; exact inv_ne_zero hnv
    refine ⟨Units.mk0 cval hc_ne, ?_⟩
    have h1 : (((‖v.1‖⁻¹ : ℝ) : ℂ) • v.1) = ((z : ℂ) * ((‖u.1‖⁻¹ : ℝ) : ℂ)) • u.1 := by
      simpa [normP, smul_smul] using hz.symm
    have h2 := congrArg (fun w => ((z : ℂ) * ((‖u.1‖⁻¹ : ℝ) : ℂ))⁻¹ • w) h1
    simp only [smul_smul] at h2
    have hinv : ((z : ℂ) * ((‖u.1‖⁻¹ : ℝ) : ℂ))⁻¹ * ((z : ℂ) * ((‖u.1‖⁻¹ : ℝ) : ℂ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hz_ne (by push_cast; exact inv_ne_zero hnu))
    rw [hinv, one_smul] at h2
    exact h2
  have hFv_pos : 0 < F (Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ)) v) :=
    (hO_closed.notMem_iff_infDist_pos hO_nonempty).mp hv_notMem
  have hFne : F (Quotient.mk _ u) ≠ F (Quotient.mk _ v) := by
    rw [hFu]; exact ne_of_lt hFv_pos
  rcases t2_separation hFne with ⟨U, V, hU, hV, huU, hvV, hdisj⟩
  exact ⟨F ⁻¹' U, F ⁻¹' V, hU.preimage hF_cont, hV.preimage hF_cont, huU, hvV,
    hdisj.preimage F⟩

private def weightedProj1ToProj1 : WeightedProj 1 → ProjSpace 1 :=
  Quotient.lift
    (fun w => Quotient.mk (projectivizationSetoid ℂ (Fin 2 → ℂ))
      ⟨![w.1 0 ^ 2, w.1 1], fun h0 => w.2 (funext fun i => Fin.cases (by
        have h : w.1 0 ^ 2 = 0 := congrFun h0 0
        exact sq_eq_zero_iff.mp h) (fun j => by
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        exact congrFun h0 1) i)⟩)
    (by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨c, hc⟩
      apply Quotient.sound
      refine ⟨c ^ 2, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · have h0 : (c : ℂ) * v 0 = u 0 := by
          have := congrFun hc 0
          simpa [wsmul] using this
        change ((c ^ 2 : ℂˣ) : ℂ) * (v 0 ^ 2) = u 0 ^ 2
        rw [Units.val_pow_eq_pow_val, ← h0]
        ring
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have h1 : (c : ℂ) ^ 2 * v 1 = u 1 := by
          have := congrFun hc 1
          simpa [wsmul] using this
        change ((c ^ 2 : ℂˣ) : ℂ) * v 1 = u 1
        rw [Units.val_pow_eq_pow_val]
        exact h1)

private lemma weightedProj1HomeoProj1 : Nonempty (WeightedProj 1 ≃ₜ ProjSpace 1) := by
  have : CompactSpace (ProjSymQuot 1) := compactSpace_projSymQuot 1
  have : CompactSpace (WeightedProj 1) :=
    ⟨by
      rw [← (esymmHomeomorph 1).range_coe]
      exact isCompact_range (esymmHomeomorph 1).continuous⟩
  have : T2Space (ProjSpace 1) := t2Space_projSpace 1
  have hcont : Continuous weightedProj1ToProj1 := by
    refine Continuous.quotient_lift ?_ _
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
    · change Continuous fun w : { v : Fin 2 → ℂ // v ≠ 0 } => w.1 0 ^ 2
      exact ((continuous_apply 0).comp continuous_subtype_val).pow 2
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change Continuous fun w : { v : Fin 2 → ℂ // v ≠ 0 } => w.1 1
      exact (continuous_apply 1).comp continuous_subtype_val
  have hbij : Function.Bijective weightedProj1ToProj1 := by
    constructor
    · intro x y hxy
      rcases Quotient.exists_rep x with ⟨u, rfl⟩
      rcases Quotient.exists_rep y with ⟨v, rfl⟩
      rcases Quotient.exact hxy with ⟨lam, hlam⟩
      rcases IsAlgClosed.exists_pow_nat_eq (lam : ℂ) (by norm_num : 0 < 2) with ⟨c, hc2⟩
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hc2
        exact lam.ne_zero hc2.symm
      have h0 : (lam : ℂ) * v.1 0 ^ 2 = u.1 0 ^ 2 := by
        simpa [Units.smul_def] using congrFun hlam 0
      have h1 : (lam : ℂ) * v.1 1 = u.1 1 := by
        simpa [Units.smul_def] using congrFun hlam 1
      have hfac : (u.1 0 - c * v.1 0) * (u.1 0 + c * v.1 0) = 0 := by
        linear_combination -h0 - v.1 0 ^ 2 * hc2
      rcases mul_eq_zero.mp hfac with hm | hp
      · apply Quotient.sound
        refine ⟨Units.mk0 c hc_ne, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
        · change c ^ 1 * v.1 0 = u.1 0
          linear_combination -hm
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          change c ^ 2 * v.1 1 = u.1 1
          rw [hc2]
          exact h1
      · apply Quotient.sound
        refine ⟨Units.mk0 (-c) (neg_ne_zero.mpr hc_ne), funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
        · change (-c) ^ 1 * v.1 0 = u.1 0
          linear_combination -hp
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          change (-c) ^ 2 * v.1 1 = u.1 1
          rw [neg_sq, hc2]
          exact h1
    · intro y
      rcases Quotient.exists_rep y with ⟨v, rfl⟩
      rcases IsAlgClosed.exists_pow_nat_eq (v.1 0) (by norm_num : 0 < 2) with ⟨z, hz2⟩
      have hw_ne : (![z, v.1 1] : Fin 2 → ℂ) ≠ 0 := by
        intro h0
        apply v.2
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hz0 : z = 0 := congrFun h0 0
          change v.1 0 = 0
          rw [← hz2, hz0, zero_pow (by norm_num)]
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          exact congrFun h0 1
      refine ⟨toWeightedProj ⟨![z, v.1 1], hw_ne⟩, ?_⟩
      apply Quotient.sound
      refine ⟨1, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · change (1 : ℂ) * v.1 0 = z ^ 2
        rw [one_mul, hz2]
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change (1 : ℂ) * v.1 1 = v.1 1
        rw [one_mul]
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective weightedProj1ToProj1 hbij)⟩

/-! ### Main Theorem -/

theorem sol : type_of% @OMA.S_mo_428874.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨esymmHomeomorph n, fun v => ⟨esymmVec_ne_zero v.2, rfl⟩⟩
  · intro n d p
    exact isWeightedHomogeneous_iff_esymm_isHomogeneous n d p
  · intro n
    exact ⟨continuous_weightedTorusAction n, (torusOrbit_properties n).1,
      (torusOrbit_properties n).2⟩
  · rcases weightedProj1HomeoProj1 with ⟨h1⟩
    exact ⟨(esymmHomeomorph 1).trans h1⟩

end

end MO428874

theorem OMA.solution : type_of% @OMA.S_mo_428874.main := MO428874.sol
