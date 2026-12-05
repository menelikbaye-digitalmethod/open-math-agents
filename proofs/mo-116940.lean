import OMAStatements.S_mo_116940

/-!
# Isolated solution of formal power series implies nonzero Jacobian determinant

Suppose `det (∂fᵢ / ∂xⱼ) = 0` in `PS n = ℂ[[x₁, ..., xₙ]]`. Since `PS n` is a domain, a nonzero
kernel vector `g` gives a `ℂ`-derivation `D = ∑ j, g j • ∂/∂xⱼ` annihilating each `f i`, hence
annihilating the image `R_sub` of the substitution homomorphism `φ : h ↦ h(f₁, ..., fₙ)` via
`MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst`. Coordinatewise division by
`Xᵢ^(kᵢ) ∈ (f₁, ..., fₙ)` and multi-index-indexed iteration prove `Module.Finite R_sub (PS n)`,
so `IsIntegral.of_finite` gives a minimal nonzero polynomial `Q ∈ R_sub[X]` satisfied by `X j₀`.
Viewing `D` as an `R_sub`-derivation and applying `Derivation.map_aeval` forces `g j₀ = 0`,
contradiction.
-/

namespace OMA.P_mo_116940

open MvPowerSeries

private abbrev PS (n : ℕ) := MvPowerSeries (Fin n) ℂ

private lemma coeff_finsuppProd_eq_zero_of_lt {n : ℕ} {f : Fin n → PS n}
    (hf : ∀ i, constantCoeff (f i) = 0) (α v : Fin n →₀ ℕ)
    (hv : v.degree < α.degree) : coeff v (α.prod fun i m => f i ^ m) = 0 := by
  rw [Finsupp.prod]
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hv)
    (le_trans ?_ (le_order_prod _ α.support)))
  exact_mod_cast Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (hf i)

private noncomputable def remFun {n : ℕ} (q_step : PS n → Fin n → PS n) (h : PS n) :
    ℕ → (Fin n →₀ ℕ) → PS n
  | 0, α => if α = 0 then h else 0
  | d + 1, α => ∑ r : Fin n, if 0 < α r then q_step (remFun q_step h d (α - Finsupp.single r 1)) r else 0

theorem main_proof :
    ∀ (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) ℂ),
      (∀ i, constantCoeff (f i) = 0) →
      (Ideal.span (Set.range f)).radical =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) →
      Matrix.det (Matrix.of fun i j : Fin n => pderiv ℂ j (f i)) ≠ 0 := by
  classical
  intro n f hf hrad hdet
  have : IsDomain (PS n) := NoZeroDivisors.to_isDomain (PS n)
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨g, hg_ne, hg_mul⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hg_ne
  change g j₀ ≠ 0 at hj₀
  let D : Derivation ℂ (PS n) (PS n) := ∑ j : Fin n, g j • pderiv ℂ j
  have hD_apply : ∀ u : PS n, D u = ∑ j : Fin n, g j * pderiv ℂ j u := fun u => by
    have hs : ∀ s : Finset (Fin n),
        (∑ j ∈ s, g j • pderiv ℂ j) u = ∑ j ∈ s, g j * pderiv ℂ j u := fun s =>
      Finset.induction_on s (by simp) fun a t hat ih => by
        simp [Finset.sum_insert hat, ih, smul_eq_mul]
    exact hs Finset.univ
  have hD_f : ∀ i : Fin n, D (f i) = 0 := fun i => by
    simpa [hD_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hg_mul i
  have hD_X : ∀ j : Fin n, D (X j) = g j := fun j => by
    simp [hD_apply, pderiv_X, Pi.single_apply]
  have hD_aeval : ∀ p : MvPolynomial (Fin n) ℂ, D (MvPolynomial.aeval f p) = 0 := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simpa [MvPowerSeries.algebraMap_apply] using D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hD_f i,
        mul_zero, mul_zero, add_zero]
  have hf_subst : HasSubst f := hasSubst_of_constantCoeff_zero hf
  let φ := substAlgHom (R := ℂ) hf_subst
  have hD_subst : ∀ u : PS n, D (φ u) = 0 := fun u => by
    ext e
    rw [map_zero]
    let N : ℕ := e.degree + 2
    let p : MvPolynomial (Fin n) ℂ := u.truncTotal N
    have htrunc : (φ u).truncTotal N = (MvPolynomial.aeval f p).truncTotal N := by
      rw [substAlgHom_apply, ← subst_coe (R := ℂ) (a := f) p]
      exact truncTotal_subst_eq_truncTotal_truncTotal_subst hf
    have hdiff : coeff e (D (φ u)) = coeff e (D (MvPolynomial.aeval f p)) := by
      simp only [hD_apply, map_sum, coeff_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ab hab => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hdeg : (ab.2 + Finsupp.single j 1).degree < N := by
        have hle : ab.2.degree ≤ e.degree := by
          rw [← hadd, map_add]; exact Nat.le_add_left _ _
        simp [N, map_add, Finsupp.degree_single]
        omega
      have hc := congrArg (MvPolynomial.coeff (ab.2 + Finsupp.single j 1)) htrunc
      rw [coeff_truncTotal _ hdeg, coeff_truncTotal _ hdeg] at hc
      rw [coeff_pderiv, coeff_pderiv, hc]
    rw [hdiff, hD_aeval p, map_zero]
  have hk_exists : ∀ i : Fin n, ∃ k : ℕ, 0 < k ∧ (X i) ^ k ∈ Ideal.span (Set.range f) := fun i => by
    have hXi : X i ∈ (Ideal.span (Set.range f)).radical := by
      rw [hrad, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
      simp [isUnit_iff_ne_zero]
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hXi
    refine ⟨k, Nat.pos_of_ne_zero fun hk0 => ?_, hk⟩
    subst hk0
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (by simpa using hk)
    simpa [hf] using congrArg constantCoeff ha
  choose k hk_pos hk_mem using hk_exists
  let B : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun i => Finset.range (k i)).image Finsupp.equivFunOnFinite.symm
  have hmem_B : ∀ d : Fin n →₀ ℕ, d ∈ B ↔ ∀ i, d i < k i := fun d => by
    simp only [B, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun ⟨a, ha, h⟩ i => h ▸ ha i, fun hd => ⟨d, hd, by ext; rfl⟩⟩
  let remSet (s : Finset (Fin n)) (u : PS n) : PS n :=
    fun d => if ∀ i ∈ s, d i < k i then coeff d u else 0
  have hrem_ideal : ∀ (s : Finset (Fin n)) (u : PS n),
      u - remSet s u ∈ Ideal.span (Set.range f) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro u
      have : remSet ∅ u = u := by
        ext d; exact if_pos fun _ h => absurd h (Finset.notMem_empty _)
      rw [this, sub_self]
      exact zero_mem _
    | insert i s hi ih =>
      intro u
      have hsplit : u - remSet (insert i s) u =
          (u - remSet s u) + (remSet s u - remSet (insert i s) u) := by ring
      rw [hsplit]
      refine Ideal.add_mem _ (ih u) ?_
      let q : PS n := fun d => coeff (d + Finsupp.single i (k i)) (remSet s u)
      have hdiv : remSet s u - remSet (insert i s) u = q * (X i) ^ (k i) := by
        ext d
        rw [map_sub, show (X i : PS n) ^ (k i) = monomial (Finsupp.single i (k i)) 1 from by
          rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one],
          coeff_mul_monomial, mul_one]
        have hle_iff : Finsupp.single i (k i) ≤ d ↔ k i ≤ d i := by
          constructor
          · intro h; simpa using h i
          · intro h j; by_cases hj : j = i
            · subst hj; simpa using h
            · simp [hj]
        by_cases hle : Finsupp.single i (k i) ≤ d
        · rw [if_pos hle]
          change (if ∀ j ∈ s, d j < k j then coeff d u else 0) -
              (if ∀ j ∈ insert i s, d j < k j then coeff d u else 0) =
            coeff (d - Finsupp.single i (k i) + Finsupp.single i (k i)) (remSet s u)
          rw [tsub_add_cancel_of_le hle]
          have hnot : ¬ ∀ j ∈ insert i s, d j < k j :=
            fun h => not_lt_of_ge (hle_iff.mp hle) (h i (Finset.mem_insert_self i s))
          by_cases hs : ∀ j ∈ s, d j < k j
          · simp only [if_pos hs, if_neg hnot, sub_zero]; exact (if_pos hs).symm
          · simp only [if_neg hs, if_neg hnot, sub_self]; exact (if_neg hs).symm
        · rw [if_neg hle]
          have hdi : d i < k i := not_le.mp (mt hle_iff.mpr hle)
          change (if ∀ j ∈ s, d j < k j then coeff d u else 0) -
              (if ∀ j ∈ insert i s, d j < k j then coeff d u else 0) = 0
          by_cases hs : ∀ j ∈ s, d j < k j
          · have hmem : ∀ j ∈ insert i s, d j < k j := fun j hj => by
              rcases Finset.mem_insert.mp hj with rfl | hj' <;> [exact hdi; exact hs j hj']
            simp [hmem]
          · simp [hs]
      rw [hdiv]
      exact Ideal.mul_mem_left _ q (hk_mem i)
  have hstep : ∀ u : PS n, ∃ q : Fin n → PS n,
      u = (∑ e ∈ B, monomial e (coeff e u)) + ∑ r : Fin n, q r * f r := fun u => by
    have hrem_univ : remSet Finset.univ u = ∑ e ∈ B, monomial e (coeff e u) := by
      ext d
      rw [map_sum]
      change (if ∀ i ∈ Finset.univ, d i < k i then coeff d u else 0) =
        ∑ e ∈ B, coeff d (monomial e (coeff e u))
      simp only [Finset.mem_univ, forall_true_left, coeff_monomial, Finset.sum_ite_eq, hmem_B]
    obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hrem_univ ▸ hrem_ideal Finset.univ u)
    exact ⟨q, eq_add_of_sub_eq' hq.symm⟩
  choose q_step hstep_eq using hstep
  let D_deg (d : ℕ) : Finset (Fin n →₀ ℕ) :=
    ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).image
      Finsupp.equivFunOnFinite.symm).filter fun α => α.degree = d
  have hmem_D : ∀ {d : ℕ} {α : Fin n →₀ ℕ}, α ∈ D_deg d ↔ α.degree = d := fun {d α} => by
    simp only [D_deg, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hdeg
    refine ⟨α, fun i => ?_, by ext; rfl⟩
    have hle : α i ≤ α.degree := by
      rw [Finsupp.degree]
      by_cases h0 : α i = 0
      · omega
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    omega
  have hrep : ∀ h : PS n, ∃ c : B → PS n, h = ∑ e : B, φ (c e) * monomial e.1 1 := fun h => by
    let rem := remFun q_step h
    have hrem_exp : ∀ N : ℕ,
        h = (∑ d ∈ Finset.range N, ∑ α ∈ D_deg d,
              (∑ e ∈ B, monomial e (coeff e (rem d α))) * (α.prod fun i m => f i ^ m)) +
            ∑ α ∈ D_deg N, rem N α * (α.prod fun i m => f i ^ m) := fun N => by
      induction N with
      | zero =>
        have hD0 : D_deg 0 = {0} := by
          ext α; simp [hmem_D, Finsupp.degree_eq_zero_iff]
        simp [hD0, rem, remFun]
      | succ N ih =>
        rw [ih, Finset.sum_range_succ, add_assoc]
        congr 1
        have hsplit : ∑ α ∈ D_deg N, rem N α * (α.prod fun i m => f i ^ m) =
            (∑ α ∈ D_deg N,
              (∑ e ∈ B, monomial e (coeff e (rem N α))) * (α.prod fun i m => f i ^ m)) +
            ∑ α ∈ D_deg N, ∑ r : Fin n, q_step (rem N α) r * f r * (α.prod fun i m => f i ^ m) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          conv_lhs => rw [hstep_eq (rem N α)]
          rw [add_mul]
          congr 1
          rw [Finset.sum_mul]
        rw [hsplit]
        congr 1
        rw [Finset.sum_comm]
        have hinner : ∀ r : Fin n,
            ∑ α ∈ D_deg N, q_step (rem N α) r * f r * (α.prod fun i m => f i ^ m) =
            ∑ β ∈ D_deg (N + 1),
              (if 0 < β r then q_step (rem N (β - Finsupp.single r 1)) r else 0) *
                (β.prod fun i m => f i ^ m) := fun r => by
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun α _ => α + Finsupp.single r 1) ?_ ?_ ?_ ?_
          · intro α hα
            rw [Finset.mem_filter, hmem_D, map_add, hmem_D.mp hα, Finsupp.degree_single]
            exact ⟨rfl, by simp⟩
          · intro α₁ _ α₂ _ h; exact add_right_cancel h
          · intro β hβ
            rw [Finset.mem_filter, hmem_D] at hβ
            have hle : Finsupp.single r 1 ≤ β := fun j => by
              by_cases hj : j = r
              · subst hj; simpa using Nat.succ_le_of_lt hβ.2
              · simp [hj]
            refine ⟨β - Finsupp.single r 1, hmem_D.mpr ?_, tsub_add_cancel_of_le hle⟩
            have hdeg : (β - Finsupp.single r 1).degree + (Finsupp.single r 1).degree = β.degree := by
              rw [← map_add, tsub_add_cancel_of_le hle]
            rw [Finsupp.degree_single, hβ.1] at hdeg
            omega
          · intro α _
            rw [add_tsub_cancel_right, mul_assoc,
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            simp [mul_comm]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        rfl
    let cFun (e : Fin n →₀ ℕ) : PS n := fun α => coeff e (rem α.degree α)
    refine ⟨fun e => cFun e.1, ?_⟩
    ext u
    let N : ℕ := u.degree + 1
    have hu_eq := congrArg (coeff u) (hrem_exp N)
    rw [map_add] at hu_eq
    have htail : coeff u (∑ α ∈ D_deg N, rem N α * (α.prod fun i m => f i ^ m)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hlt : ab.2.degree < α.degree := by
        have hle : ab.2.degree ≤ u.degree := by
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, map_add]
          exact Nat.le_add_left _ _
        rw [hmem_D.mp hα]; omega
      rw [coeff_finsuppProd_eq_zero_of_lt hf α ab.2 hlt, mul_zero]
    rw [htail, add_zero] at hu_eq
    have hlhs : coeff u (∑ d ∈ Finset.range N, ∑ α ∈ D_deg d,
        (∑ e ∈ B, monomial e (coeff e (rem d α))) * (α.prod fun i m => f i ^ m)) =
        ∑ e ∈ B, ∑ d ∈ Finset.range N, ∑ α ∈ D_deg d,
          coeff e (rem d α) *
            if e ≤ u then coeff (u - e) (α.prod fun i m => f i ^ m) else 0 := by
      have hterm : ∀ d (α e : Fin n →₀ ℕ),
          coeff u (monomial e (coeff e (rem d α)) * (α.prod fun i m => f i ^ m)) =
          coeff e (rem d α) * if e ≤ u then coeff (u - e) (α.prod fun i m => f i ^ m) else 0 :=
        fun d α e => by
          rw [mul_comm, coeff_mul_monomial]
          split_ifs <;> ring
      simp_rw [map_sum, Finset.sum_mul, map_sum, hterm]
      simp_rw [Finset.sum_comm (t := B)]
    rw [hu_eq, hlhs, Finset.sum_coe_sort B (fun e => φ (cFun e) * monomial e 1), map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeff_mul_monomial, mul_one]
    split_ifs with heu
    · rw [substAlgHom_apply, coeff_subst hf_subst (cFun e) (u - e)]
      let S_fin : Finset (Fin n →₀ ℕ) := (Finset.range N).biUnion D_deg
      have hsupp : Function.support (fun α => coeff α (cFun e) •
          coeff (u - e) (α.prod fun i m => f i ^ m)) ⊆ S_fin := fun α hα => by
        rw [Function.mem_support] at hα
        have hlt : α.degree < N := by
          by_contra hge
          apply hα
          have hsub : (u - e).degree < α.degree := by
            have hle : (u - e).degree ≤ u.degree := Finsupp.degree_mono tsub_le_self
            omega
          rw [coeff_finsuppProd_eq_zero_of_lt hf α (u - e) hsub, smul_zero]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨α.degree, Finset.mem_range.mpr hlt, hmem_D.mpr rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun α hα => ?_
        simp only [smul_eq_mul]
        change coeff e (rem d α) * _ = cFun e α * _
        simp only [cFun, hmem_D.mp hα]
      · intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro α h₁ h₂
        exact hne ((hmem_D.mp h₁).symm.trans (hmem_D.mp h₂))
    · simp
  let R_sub := φ.range
  have hfin : Module.Finite R_sub (PS n) := by
    refine ⟨⟨B.image fun e => monomial e 1, ?_⟩⟩
    rw [eq_top_iff]
    intro h _
    obtain ⟨c, rfl⟩ := hrep h
    refine Submodule.sum_mem _ fun e _ => ?_
    exact Submodule.smul_mem _ (⟨φ (c e), c e, rfl⟩ : R_sub)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ e.2)))
  obtain ⟨P, hP_monic, hP_eval⟩ := IsIntegral.of_finite (R := R_sub) (X j₀ : PS n)
  let P_nat : ℕ → Prop := fun d => ∃ Q : Polynomial R_sub,
    Q ≠ 0 ∧ Q.natDegree = d ∧ Polynomial.aeval (X j₀ : PS n) Q = 0
  have hex_d : ∃ d, P_nat d := ⟨P.natDegree, P, hP_monic.ne_zero, rfl, hP_eval⟩
  rcases Nat.find_spec hex_d with ⟨Q, hQ_ne, hQ_deg, hQ_eval⟩
  have hQ_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero fun hd0 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ_ne hQ_eval
    exact (by simpa using hQ_ne : Q.coeff 0 ≠ 0) (Subtype.ext (by simpa using hQ_eval))
  have : CharZero (PS n) := ⟨fun a b hab => by simpa using congrArg constantCoeff hab⟩
  have : CharZero R_sub := ⟨fun a b hab => Nat.cast_injective (congrArg Subtype.val hab)⟩
  have hQ'_ne : Polynomial.derivative Q ≠ 0 := fun hzero => by
    have hc := congrArg (fun S : Polynomial R_sub => S.coeff (Q.natDegree - 1)) hzero
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hQ_pos] at hc
    have hnat : ((Q.natDegree - 1 : ℕ) : R_sub) + 1 ≠ 0 := by
      have : ((Q.natDegree - 1 : ℕ) : R_sub) + 1 = ((Q.natDegree : ℕ) : R_sub) := by
        exact_mod_cast Nat.sub_add_cancel hQ_pos
      rw [this]
      exact_mod_cast hQ_pos.ne'
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hnat hc
  have hQ'_eval : Polynomial.aeval (X j₀ : PS n) (Polynomial.derivative Q) ≠ 0 := fun hev =>
    Nat.find_min hex_d (hQ_deg.symm ▸ Polynomial.natDegree_derivative_lt hQ_pos.ne')
      ⟨Polynomial.derivative Q, hQ'_ne, rfl, hev⟩
  let D_sub : Derivation R_sub (PS n) (PS n) :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun r u => by
        obtain ⟨v, hv⟩ := r.2
        have hDv : D r.1 = 0 := by rw [← hv]; exact hD_subst v
        change D (r.1 * u) = r.1 * D u
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDv, mul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have hD_Q : D_sub (Polynomial.aeval (X j₀ : PS n) Q) =
      Polynomial.aeval (X j₀ : PS n) (Polynomial.derivative Q) * g j₀ := by
    rw [Derivation.map_aeval, smul_eq_mul]
    exact congrArg _ (hD_X j₀)
  rw [hQ_eval, map_zero] at hD_Q
  rcases mul_eq_zero.mp hD_Q.symm with hzero | hg0
  · exact hQ'_eval hzero
  · exact hj₀ hg0

end OMA.P_mo_116940

theorem OMA.solution : type_of% @OMA.S_mo_116940.main :=
  OMA.P_mo_116940.main_proof
