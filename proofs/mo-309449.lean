import OMAStatements.S_mo_309449
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open Filter Finset
open scoped BigOperators Topology

namespace CarlemanProof

open OMA.S_mo_309449

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]

@[local simp] private lemma exponents_zero (k m : ℕ) : exponents k m 0 = k := by
  simp [exponents]

@[local simp] private lemma exponents_one (k m : ℕ) : exponents k m 1 = m := by
  simp [exponents]

private lemma exponents_eq (d : Fin 2 →₀ ℕ) : exponents (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

@[local simp] private lemma degree_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma degree_exponents (k m : ℕ) : (exponents k m).degree = k + m := by simp

private lemma prod_two {R : Type*} [CommMonoid R] (d : Fin 2 →₀ ℕ) (z : Fin 2 → R) :
    (d.prod fun i n ↦ z i ^ n) = z 0 ^ d 0 * z 1 ^ d 1 := by
  rw [Finsupp.prod_pow, Fin.prod_univ_two]

private lemma same_card_perm {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ t ↔ i ∈ s := by
  classical
  have hin : Fintype.card (↑(s : Set (Fin n))) = Fintype.card (↑(t : Set (Fin n))) := by
    simpa using h
  have hout : Fintype.card (↑((s : Set (Fin n))ᶜ)) =
      Fintype.card (↑((t : Set (Fin n))ᶜ)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hin]
  let e := (Fintype.equivFinOfCardEq hin).trans (Fintype.equivFin _).symm
  let e' := (Fintype.equivFinOfCardEq hout).trans (Fintype.equivFin _).symm
  refine ⟨(Equiv.Set.sumCompl (s : Set (Fin n))).symm.trans
    ((Equiv.sumCongr e e').trans (Equiv.Set.sumCompl (t : Set (Fin n)))), ?_⟩
  intro i
  by_cases hi : i ∈ s
  · simp only [hi, iff_true, Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_mem (s := (s : Set (Fin n))) hi, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    exact (e ⟨i, hi⟩).property
  · simp only [hi, iff_false, Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_notMem (s := (s : Set (Fin n))) hi, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    exact (e' ⟨i, hi⟩).property

private lemma sum_axis (z : Plane 𝕜) : z 0 • axis 0 + z 1 • axis 1 = z := by
  ext i
  fin_cases i <;> simp [axis]

/- Expand the diagonal in the coordinate directions and group terms by the first exponent. -/
private lemma diagonal_mixed {f : Plane 𝕜 → 𝕜} {a : Plane 𝕜}
    {p : FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p a r) (n : ℕ) (z : Plane 𝕜) :
    p n (fun _ ↦ z) = ∑ k ∈ range (n + 1),
      mixedCoeff f a (exponents k (n - k)) * z 0 ^ k * z 1 ^ (n - k) := by
  classical
  let q := iteratedFDeriv 𝕜 n f a
  let v (k : ℕ) : Fin n → Plane 𝕜 := fun i ↦ if i.val < k then axis 0 else axis 1
  have hsym : ∀ (w : Fin n → Plane 𝕜) (σ : Equiv.Perm (Fin n)), q (w ∘ σ) = q w :=
    hp.analyticAt.contDiffAt.iteratedFDeriv_comp_perm
  have hpiece (s : Finset (Fin n)) :
      q (s.piecewise (fun _ ↦ z 0 • axis 0) (fun _ ↦ z 1 • axis 1)) =
        (z 0 ^ s.card * z 1 ^ (n - s.card)) * q (v s.card) := by
    let t : Finset (Fin n) := univ.filter (fun i ↦ i.val < s.card)
    have ht : t.card = s.card := by
      rw [Fin.card_filter_val_lt, min_eq_right (by simpa using card_le_univ s)]
    obtain ⟨σ, hσ⟩ := same_card_perm s t ht.symm
    have hv : s.piecewise (fun _ ↦ (axis 0 : Plane 𝕜)) (fun _ ↦ axis 1) =
        v s.card ∘ σ := by
      funext i
      simpa [v, t, Finset.piecewise, Function.comp_def] using
        (show (if i ∈ s then (axis 0 : Plane 𝕜) else axis 1) =
          (if σ i ∈ t then axis 0 else axis 1) by
            by_cases hi : i ∈ s
            · rw [if_pos hi, if_pos ((hσ i).2 hi)]
            · rw [if_neg hi, if_neg (mt (hσ i).1 hi)])
    have hs : s.piecewise (fun _ ↦ z 0 • axis 0) (fun _ ↦ z 1 • axis 1) =
      fun i ↦ (s.piecewise (fun _ ↦ z 0) (fun _ ↦ z 1) i) •
        (s.piecewise (fun _ ↦ (axis 0 : Plane 𝕜)) (fun _ ↦ axis 1) i) := by
      funext i; by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hs, q.map_smul_univ, hv, hsym, Finset.prod_piecewise]
    simp only [Finset.univ_inter, Finset.prod_const, ← Finset.compl_eq_univ_sdiff,
      Finset.card_compl, Fintype.card_fin, smul_eq_mul]
  have hn : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply (mul_right_inj' hn).mp
  rw [show (n.factorial : 𝕜) * p n (fun _ ↦ z) = q (fun _ ↦ z) by
    simpa [q, nsmul_eq_mul] using hp.factorial_smul z n]
  have hsplit : (fun _ : Fin n ↦ z) = (fun _ ↦ z 0 • axis 0) + (fun _ ↦ z 1 • axis 1) :=
    funext fun _ ↦ (sum_axis z).symm
  rw [hsplit, q.map_add_univ, mul_sum]
  simp_rw [hpiece]
  rw [← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun k ↦ z 0 ^ k * z 1 ^ (n - k) * q (v k))]
  simp only [Fintype.card_fin, card_univ]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hn' : k + (n - k) = n := Nat.add_sub_of_le hk'
  have hc : ((n.choose k : ℕ) : 𝕜) * ((k.factorial : 𝕜) * ((n - k).factorial : 𝕜)) =
      (n.factorial : 𝕜) := by
    exact_mod_cast (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk'] :
      n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
  have hq : mixedCoeff f a (exponents k (n - k)) =
      q (v k) / (↑k.factorial * ↑(n - k).factorial) := by
    unfold mixedCoeff
    simp only [exponents_zero, exponents_one]
    generalize he : (exponents k (n - k)).degree = N
    have : N = n := by simpa [degree_exponents, hn'] using he.symm
    clear he
    subst N
    rfl
  rw [hq, ← hc, nsmul_eq_mul]
  field_simp [Nat.factorial_ne_zero]

private def homPoly (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) (n : ℕ) : MvPolynomial (Fin 2) 𝕜 :=
  ∑ k ∈ range (n + 1), MvPolynomial.monomial (exponents k (n - k))
    (mixedCoeff f a (exponents k (n - k)))

private lemma coeff_homPoly (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) (n : ℕ)
    (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (homPoly f a n) = if d.degree = n then mixedCoeff f a d else 0 := by
  classical
  unfold homPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hdeg (k : ℕ) (hk : k ∈ range (n + 1)) : (exponents k (n - k)).degree = n := by
    rw [degree_exponents, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  by_cases hd : d.degree = n
  · rw [if_pos hd, Finset.sum_eq_single (d 0)]
    · have he : exponents (d 0) (n - d 0) = d := by
        rw [← hd, degree_two, Nat.add_sub_cancel_left, exponents_eq]
      simp [he]
    · intro k hk hne
      have he : exponents k (n - k) ≠ d := by
        intro e
        exact hne (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) e)
      simp [he]
    · exact fun hn ↦ (hn (mem_range.mpr (by rw [degree_two] at hd; omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro k hk
    have he : exponents k (n - k) ≠ d := fun e ↦ hd (e ▸ hdeg k hk)
    simp [he]

private lemma eval_homPoly {f : Plane 𝕜 → 𝕜} {a : Plane 𝕜}
    {p : FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜}
    (hp : HasFPowerSeriesAt f p a) (n : ℕ) (z : Plane 𝕜) :
    MvPolynomial.eval z (homPoly f a n) = p n (fun _ ↦ z) := by
  obtain ⟨r, hr⟩ := hp
  rw [diagonal_mixed hr]
  simp [homPoly, MvPolynomial.eval_monomial, mul_assoc]

@[local simp] private lemma coeff_taylor (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜)
    (d : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d (taylor f a) = mixedCoeff f a d := rfl

private lemma trunc_taylor (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) (N : ℕ) :
    (taylor f a).truncTotal N = ∑ n ∈ range N, homPoly f a n := by
  classical
  ext d
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  simp [MvPolynomial.coeff_sum, coeff_homPoly]

private lemma eval_trunc_taylor {f : Plane 𝕜 → 𝕜} {a : Plane 𝕜}
    {p : FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜}
    (hp : HasFPowerSeriesAt f p a) (N : ℕ) (z : Plane 𝕜) :
    MvPolynomial.eval z ((taylor f a).truncTotal N) = p.partialSum N z := by
  simp [trunc_taylor, FormalMultilinearSeries.partialSum, eval_homPoly hp]

private def monomialMap (n k : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ Plane 𝕜) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin n) 𝕜).compContinuousLinearMap
    (fun i ↦ ContinuousLinearMap.proj (if i.val < k then 0 else 1))

private lemma monomialMap_diagonal {n k : ℕ} (hk : k ≤ n) (z : Plane 𝕜) :
    monomialMap n k (fun _ ↦ z) = z 0 ^ k * z 1 ^ (n - k) := by
  classical
  let s : Finset (Fin n) := univ.filter (fun i ↦ i.val < k)
  have hs : s.card = k := by rw [Fin.card_filter_val_lt, min_eq_right hk]
  change (∏ i : Fin n, z (if i.val < k then 0 else 1)) = _
  have he : (fun i : Fin n ↦ z (if i.val < k then 0 else 1)) =
      s.piecewise (fun _ ↦ z 0) (fun _ ↦ z 1) := by
    funext i; by_cases hi : i.val < k <;> simp [s, Finset.piecewise, hi]
  rw [he, Finset.prod_piecewise]
  simp only [Finset.univ_inter, Finset.prod_const, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, Fintype.card_fin, hs]

/- Each homogeneous polynomial gives the diagonal of one multilinear coefficient. -/
private def polySeries (q : MvPolynomial (Fin 2) 𝕜) :
    FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜 :=
  fun n ↦ ∑ d ∈ q.support with d.degree = n, q.coeff d • monomialMap n (d 0)

private lemma polySeries_diagonal (q : MvPolynomial (Fin 2) 𝕜) (n : ℕ) (z : Plane 𝕜) :
    polySeries q n (fun _ ↦ z) = MvPolynomial.eval z (MvPolynomial.homogeneousComponent n q) := by
  classical
  rw [polySeries, _root_.sum_apply,
    MvPolynomial.homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg := (mem_filter.mp hd).2
  rw [degree_two] at hdeg
  simp only [smul_apply, MvPolynomial.eval_monomial, prod_two]
  rw [monomialMap_diagonal (n := n) (k := d 0) (by omega), smul_eq_mul]
  rw [show n - d 0 = d 1 by omega]

private lemma poly_hasSeries (q : MvPolynomial (Fin 2) 𝕜) :
    HasFPowerSeriesAt (fun z ↦ MvPolynomial.eval z q) (polySeries q) (0 : Plane 𝕜) := by
  classical
  have hz : ∀ n, q.totalDegree + 1 ≤ n → polySeries q n = 0 := by
    intro n hn
    unfold polySeries
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hmem, hdeg⟩ := mem_filter.mp hd
    have hle : d.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree hmem
    omega
  refine ((polySeries q).hasFiniteFPowerSeriesOnBall_of_finite hz).hasFiniteFPowerSeriesAt
    |>.hasFPowerSeriesAt.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [FormalMultilinearSeries.sum_of_finite _ hz, FormalMultilinearSeries.partialSum]
  simp_rw [polySeries_diagonal, ← map_sum]
  rw [MvPolynomial.sum_homogeneousComponent]

private lemma coeff_eq_of_diagonal {f g : Plane 𝕜 → 𝕜} {a b : Plane 𝕜}
    {p q : FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜}
    (hp : HasFPowerSeriesAt f p a) (hq : HasFPowerSeriesAt g q b)
    (d : Fin 2 →₀ ℕ) (h : ∀ z : Plane 𝕜, p d.degree (fun _ ↦ z) = q d.degree (fun _ ↦ z)) :
    MvPowerSeries.coeff d (taylor f a) = MvPowerSeries.coeff d (taylor g b) := by
  have he : homPoly f a d.degree = homPoly g b d.degree := by
    apply MvPolynomial.funext
    intro z
    rw [eval_homPoly hp, eval_homPoly hq, h]
  simpa [coeff_homPoly] using congrArg (MvPolynomial.coeff d) he

private lemma taylor_eval (q : MvPolynomial (Fin 2) 𝕜) :
    taylor (fun z ↦ MvPolynomial.eval z q) 0 = q.toMvPowerSeries := by
  ext d
  have he : homPoly (fun z ↦ MvPolynomial.eval z q) 0 d.degree =
      MvPolynomial.homogeneousComponent d.degree q := by
    apply MvPolynomial.funext
    intro z
    rw [eval_homPoly (poly_hasSeries q), polySeries_diagonal]
  simpa [coeff_homPoly, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_coe]
    using congrArg (MvPolynomial.coeff d) he


private def cut {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (N : ℕ) (p : FormalMultilinearSeries 𝕜 (Plane 𝕜) E) :
    FormalMultilinearSeries 𝕜 (Plane 𝕜) E :=
  fun n ↦ if n < N then p n else 0

private lemma cut_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (N : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Plane 𝕜) E) (z : Plane 𝕜) :
    (cut N p).sum z = p.partialSum N z := by
  rw [FormalMultilinearSeries.sum_of_finite (n := N) _ (fun m hm ↦ by simp [cut, not_lt.mpr hm])]
  unfold FormalMultilinearSeries.partialSum
  exact Finset.sum_congr rfl fun n hn ↦ by simp [cut, mem_range.mp hn]

private lemma cut_hasSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (N : ℕ)
    (p : FormalMultilinearSeries 𝕜 (Plane 𝕜) E) :
    HasFPowerSeriesAt (p.partialSum N) (cut N p) 0 :=
  ((cut N p).hasFiniteFPowerSeriesOnBall_of_finite (n := N)
    (fun m hm ↦ by simp [cut, not_lt.mpr hm])).hasFiniteFPowerSeriesAt.hasFPowerSeriesAt.congr
    (Filter.Eventually.of_forall (cut_sum N p))

private lemma cut_comp_eq {p : FormalMultilinearSeries 𝕜 (Plane 𝕜) (Plane 𝕜)}
    {q : FormalMultilinearSeries 𝕜 (Plane 𝕜) 𝕜} {n N : ℕ} (hn : n < N) :
    (q.comp p) n = ((cut N q).comp (cut N p)) n := by
  ext v
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cut, if_pos (c.length_le.trans_lt hn)]
  congr 1
  funext i
  simp [FormalMultilinearSeries.applyComposition, cut, (c.blocksFun_le i).trans_lt hn]

private lemma constantCoeff_taylor (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜) :
    MvPowerSeries.constantCoeff (taylor f a) = f a := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_taylor]
  unfold mixedCoeff
  simp only [Finsupp.zero_apply, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
  generalize he : (0 : Fin 2 →₀ ℕ).degree = n
  have hn : n = 0 := he.symm.trans (map_zero Finsupp.degree)
  clear he
  subst n
  exact iteratedFDeriv_zero_apply _

private lemma subst_poly (Q : MvPolynomial (Fin 2) 𝕜) (P : Fin 2 → MvPolynomial (Fin 2) 𝕜) :
    Q.toMvPowerSeries.subst (fun i ↦ (P i).toMvPowerSeries) =
      (MvPolynomial.aeval P Q).toMvPowerSeries := by
  rw [MvPowerSeries.subst_coe]
  let c := (MvPolynomial.coeToMvPowerSeries.algHom (R := 𝕜) (σ := Fin 2) 𝕜)
  have he : MvPolynomial.aeval (fun i ↦ (P i).toMvPowerSeries) =
      c.comp (MvPolynomial.aeval P) := by
    ext i
    simp [c]
  exact DFunLike.congr_fun he Q

/- At a fixed coefficient, both kinds of substitution depend on the same finite Taylor jets. -/
private lemma taylor_comp (f : Plane 𝕜 → 𝕜) (G : Plane 𝕜 → Plane 𝕜)
    (hG : AnalyticAt 𝕜 G 0) (hf : AnalyticAt 𝕜 f (G 0)) :
    taylor (f ∘ G) 0 = (taylor f (G 0)).subst (innerSeries G) := by
  let H : Plane 𝕜 → Plane 𝕜 := fun z ↦ G z - G 0
  have hH₀ : H 0 = 0 := sub_self _
  have hH : AnalyticAt 𝕜 H 0 := hG.sub analyticAt_const
  obtain ⟨p, r, hp⟩ := hH
  obtain ⟨q, hq⟩ := hf
  let F : Plane 𝕜 → 𝕜 := fun z ↦ f (z - -G 0)
  have hF : HasFPowerSeriesAt F q 0 := by simpa [F] using hq.comp_sub (-G 0)
  have hComp : HasFPowerSeriesAt (f ∘ G) (q.comp p) (0 : Plane 𝕜) := by
    have h := (show HasFPowerSeriesAt F q (H 0) by rw [hH₀]; exact hF).comp
      (show HasFPowerSeriesAt H p 0 from ⟨r, hp⟩)
    apply h.congr
    exact Filter.Eventually.of_forall fun z ↦ by simp [F, H]
  have hConst : ∀ i, MvPowerSeries.constantCoeff (innerSeries G i) = 0 := by
    intro i
    simp [innerSeries, constantCoeff_taylor]
  ext e
  let N := e.degree + 1
  have heN : e.degree < N := Nat.lt_succ_self _
  let Q := (taylor f (G 0)).truncTotal N
  let P (i : Fin 2) := (innerSeries G i).truncTotal N
  let W := MvPolynomial.aeval P Q
  have hVec (z : Plane 𝕜) : p.partialSum N z = fun i ↦ MvPolynomial.eval z (P i) := by
    funext i
    let L : Plane 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.proj i
    have hi : HasFPowerSeriesAt (fun z ↦ G z i - G 0 i)
        (L.compFormalMultilinearSeries p) 0 :=
      (L.comp_hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
    rw [show P i = (taylor (fun z ↦ G z i - G 0 i) 0).truncTotal N from rfl,
      eval_trunc_taylor hi]
    simp [L, FormalMultilinearSeries.partialSum, ContinuousLinearMap.compFormalMultilinearSeries_apply]
  have hp₀ : p.partialSum N 0 = 0 := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_eq_single 0]
    · exact (hp.coeff_zero _).trans hH₀
    · intro n _ hn
      exact (p n).map_coord_zero (i := ⟨0, Nat.pos_of_ne_zero hn⟩) (by rfl)
    · exact fun h ↦ (h (mem_range.mpr (Nat.zero_lt_succ _))).elim
  have hCut : HasFPowerSeriesAt (fun z ↦ MvPolynomial.eval z W)
      ((cut N q).comp (cut N p)) (0 : Plane 𝕜) := by
    have hOuter : HasFPowerSeriesAt (q.partialSum N) (cut N q) (p.partialSum N 0) := by
      rw [hp₀]
      exact cut_hasSeries N q
    apply (hOuter.comp (cut_hasSeries N p)).congr
    exact Filter.Eventually.of_forall fun z ↦ by
      change q.partialSum N (p.partialSum N z) = MvPolynomial.eval z (MvPolynomial.aeval P Q)
      rw [← eval_trunc_taylor hq, hVec]
      simpa only [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, Q, Function.comp_def] using
        (MvPolynomial.eval_assoc P z Q)
  calc
    MvPowerSeries.coeff e (taylor (f ∘ G) 0) =
        MvPowerSeries.coeff e (taylor (fun z ↦ MvPolynomial.eval z W) 0) :=
      coeff_eq_of_diagonal hComp hCut e (fun z ↦ by rw [cut_comp_eq heN])
    _ = MvPowerSeries.coeff e (W.toMvPowerSeries) := by rw [taylor_eval]
    _ = MvPowerSeries.coeff e ((taylor f (G 0)).subst (innerSeries G)) := by
      have ht := congrArg (MvPolynomial.coeff e)
        (MvPowerSeries.truncTotal_subst (f := taylor f (G 0)) (k := N) hConst)
      rw [MvPowerSeries.coeff_truncTotal _ heN, MvPowerSeries.coeff_truncTotal _ heN,
        subst_poly Q P] at ht
      exact ht.symm

private lemma add_poly_coeff (j k m : ℕ) :
    MvPolynomial.coeff (exponents k m)
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) 𝕜) ^ j) =
      if k + m = j then (j.choose k : 𝕜) else 0 := by
  simpa [Finset.mem_antidiagonal] using
    (MvPolynomial.coeff_add_pow (R := 𝕜) (exponents k m) j)

private lemma taylor_coordinate (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g 0) (i : Fin 2) :
    taylor (fun z ↦ g (z i)) 0 = (oneVarTaylor g).subst (MvPowerSeries.X i) := by
  classical
  obtain ⟨p, r, hp⟩ := hg
  let L : Plane 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.proj i
  have hbase : HasFPowerSeriesAt g p (L 0) := by
    simpa only [map_zero] using hp.hasFPowerSeriesAt
  have h : HasFPowerSeriesAt (fun z ↦ g (z i)) (p.compContinuousLinearMap L) 0 :=
    hbase.compContinuousLinearMap
  ext e
  let n := e.degree
  have hn : p n (fun _ ↦ 1) = iteratedDeriv n g 0 / (n.factorial : 𝕜) := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).2
    rw [mul_comm]
    simpa [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hp.factorial_smul (1 : 𝕜) n
  have hpoly : homPoly (fun z ↦ g (z i)) 0 n =
      MvPolynomial.monomial (Finsupp.single i n) (p n (fun _ ↦ 1)) := by
    apply MvPolynomial.funext
    intro z
    rw [eval_homPoly h, MvPolynomial.eval_monomial]
    change p n (fun _ ↦ z i) =
      p n (fun _ ↦ 1) * (Finsupp.single i n).prod (fun j m ↦ z j ^ m)
    rw [Finsupp.prod_single_index (h := fun j m ↦ z j ^ m) (pow_zero _)]
    rw [mul_comm]
    simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (p n).map_smul_univ (fun _ : Fin n ↦ z i) (fun _ ↦ (1 : 𝕜))
  have he := congrArg (MvPolynomial.coeff e) hpoly
  rw [coeff_homPoly, if_pos rfl, MvPolynomial.coeff_monomial] at he
  rw [PowerSeries.coeff_subst_single, oneVarTaylor, PowerSeries.coeff_mk]
  change mixedCoeff (fun z ↦ g (z i)) 0 e = _
  rw [he, hn]
  have hiff : Finsupp.single i n = e ↔ e = Finsupp.single i (e i) := by
    constructor
    · intro h'
      have hni : n = e i := by
        simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d i) h'
      simpa only [hni] using h'.symm
    · intro h'
      have hni : n = e i := by
        simpa [n, Finsupp.degree_single] using congrArg Finsupp.degree h'
      simpa only [hni] using h'.symm
  by_cases h' : e = Finsupp.single i (e i)
  · have hni : n = e i := by
      change e.degree = e i
      conv_lhs => rw [h']
      exact Finsupp.degree_single _ _
    rw [if_pos (hiff.mpr h'), if_pos h', hni]
  · rw [if_neg (mt hiff.mp h'), if_neg h']

private lemma coeff_coordinate_product (a b : PowerSeries 𝕜) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (a.subst (MvPowerSeries.X 0) * b.subst (MvPowerSeries.X 1)) =
      PowerSeries.coeff (e 0) a * PowerSeries.coeff (e 1) b := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
    (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
  · simp [PowerSeries.coeff_subst_single]
  · intro d hd hne
    by_contra hn
    obtain ⟨h0, h1⟩ := ne_zero_and_ne_zero_of_mul hn
    simp only [PowerSeries.coeff_subst_single, ne_eq, ite_eq_right_iff,
      not_forall, exists_prop] at h0 h1
    have hsum := mem_antidiagonal.mp hd
    have h01 : d.2 0 = 0 := by
      simpa [Finsupp.single_apply] using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h1.1
    have h10 : d.1 1 = 0 := by
      simpa [Finsupp.single_apply] using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h0.1
    have he0 : d.1 0 = e 0 := by
      simpa [Finsupp.add_apply, h01] using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hsum
    have he1 : d.2 1 = e 1 := by
      simpa [Finsupp.add_apply, h10] using congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hsum
    exact hne (Prod.ext (he0 ▸ h0.1) (he1 ▸ h1.1))
  · intro hn
    exact (hn (mem_antidiagonal.mpr (exponents_eq e))).elim

private lemma separated_product (g h : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g 0)
    (hh : AnalyticAt 𝕜 h 0) (d e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (d.prod fun i n ↦ innerSeries (separated g h) i ^ n) =
      PowerSeries.coeff (e 0) (oneVarTaylor (fun x ↦ g x - g 0) ^ d 0) *
      PowerSeries.coeff (e 1) (oneVarTaylor (fun x ↦ h x - h 0) ^ d 1) := by
  have h0 : innerSeries (separated g h) 0 =
      (oneVarTaylor (fun x ↦ g x - g 0)).subst (MvPowerSeries.X 0) :=
    taylor_coordinate _ (hg.sub analyticAt_const) 0
  have h1 : innerSeries (separated g h) 1 =
      (oneVarTaylor (fun x ↦ h x - h 0)).subst (MvPowerSeries.X 1) :=
    taylor_coordinate _ (hh.sub analyticAt_const) 1
  rw [prod_two, h0, h1, ← PowerSeries.subst_pow (PowerSeries.HasSubst.X 0),
    ← PowerSeries.subst_pow (PowerSeries.HasSubst.X 1), coeff_coordinate_product]

end

end CarlemanProof

open CarlemanProof OMA.S_mo_309449 in
theorem OMA.solution : type_of% @OMA.S_mo_309449.main := by
  intro 𝕜 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f a hf j
    have hfPow : AnalyticAt 𝕜 (fun x ↦ f x ^ j) a := hf.pow j
    obtain ⟨p, r, hp⟩ := hfPow
    filter_upwards [hp.eventually_hasSum] with z hz
    simpa only [diagonal_mixed hp, row, coeff_taylor] using hz
  · intro j k m
    let Q : MvPolynomial (Fin 2) 𝕜 := (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j
    have h : (fun z : Plane 𝕜 ↦ (z 0 + z 1) ^ j) = fun z ↦ MvPolynomial.eval z Q := by
      funext z; simp [Q]
    rw [row, h, taylor_eval, MvPolynomial.coeff_coe]
    exact add_poly_coeff j k m
  · intro f G hG hf j e
    let F : Plane 𝕜 → 𝕜 := fun z ↦ f z ^ j
    have hSub : MvPowerSeries.HasSubst (innerSeries G) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        simp [innerSeries, constantCoeff_taylor]
    refine ⟨?_, ?_⟩
    · change (fun d ↦ MvPowerSeries.coeff d (row f (G 0) j) *
          MvPowerSeries.coeff e (d.prod fun i n ↦ innerSeries G i ^ n)).HasFiniteSupport
      simpa only [smul_eq_mul] using
        MvPowerSeries.coeff_subst_finite hSub (row f (G 0) j) e
    · change MvPowerSeries.coeff e (taylor (F ∘ G) 0) = _
      rw [taylor_comp F G hG (hf.pow j), MvPowerSeries.coeff_subst hSub]
      simp only [row, F, contractionTerm, smul_eq_mul]
  · exact separated_product
