import OMAStatements.S_mo_371756

open Set Filter Metric MvPolynomial

namespace OMA.S_mo_371756.Proof

/-! ### Basic `PolySpace` and `toMvPoly` API -/

private lemma mem_monomialIndex_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialIndex n d ↔ (∑ i : Fin n, α i) ≤ d := by
  simp only [monomialIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hi : α i ≤ ∑ j : Fin n, α j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega

private lemma degree_equivFunOnFinite_symm {n : ℕ} (α : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm α).degree = ∑ i : Fin n, α i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simpa [Finsupp.mem_support_iff] using hi

private noncomputable def ofMvPoly {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : PolySpace n d :=
  WithLp.toLp 2 (fun α : monomialIndex n d =>
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α.1) p)

private lemma coeff_toMvPoly {n d : ℕ} (c : PolySpace n d) (α : monomialIndex n d) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α.1) (toMvPoly c) = c.ofLp α := by
  dsimp [toMvPoly]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have hne : Finsupp.equivFunOnFinite.symm β.1 ≠ Finsupp.equivFunOnFinite.symm α.1 := by
      intro heq
      apply hβα
      apply Subtype.ext
      exact Finsupp.equivFunOnFinite.symm.injective heq
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma toMvPoly_ofMvPoly {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) : toMvPoly (ofMvPoly (d := d) p) = p := by
  ext s
  by_cases hs : s.degree ≤ d
  · have hmem : (s : Fin n → ℕ) ∈ monomialIndex n d := by
      rw [mem_monomialIndex_iff]
      have hdeg : ∑ i : Fin n, s i = s.degree := by
        rw [Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simpa [Finsupp.mem_support_iff] using hi).symm
      rw [hdeg]
      exact hs
    let α : monomialIndex n d := ⟨s, hmem⟩
    have hsymm : Finsupp.equivFunOnFinite.symm α.1 = s := by
      ext i; rfl
    rw [← hsymm, coeff_toMvPoly]
    simp [ofMvPoly, hsymm]
  · have hp0 : MvPolynomial.coeff s p = 0 := by
      by_contra hne
      have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : s.degree ≤ p.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hmem
      exact hs (le_trans hle hp)
    rw [hp0]
    dsimp [toMvPoly]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [MvPolynomial.coeff_monomial]
    have hne : Finsupp.equivFunOnFinite.symm α.1 ≠ s := by
      intro heq
      apply hs
      rw [← heq, degree_equivFunOnFinite_symm]
      exact mem_monomialIndex_iff.mp α.2
    simp [hne]

private lemma totalDegree_toMvPoly_le {n d : ℕ} (c : PolySpace n d) :
    (toMvPoly c).totalDegree ≤ d := by
  dsimp [toMvPoly]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun α _ => ?_
  refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.equivFunOnFinite.symm α.1) (c.ofLp α)) ?_
  have hdeg : (Finsupp.equivFunOnFinite.symm α.1).sum (fun _ => id) = ∑ i : Fin n, α.1 i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  rw [hdeg]
  exact mem_monomialIndex_iff.mp α.2

private lemma eval_toMvPoly {n d : ℕ} (c : PolySpace n d) (x : Fin n → ℝ) :
    MvPolynomial.eval x (toMvPoly c) =
      ∑ α : monomialIndex n d, c.ofLp α * ∏ i : Fin n, (x i) ^ (α.1 i) := by
  dsimp [toMvPoly]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro _; simp

private lemma eval_toMvPoly_sub_bound {n d : ℕ} (c c₀ : PolySpace n d)
    {x : Fin n → ℝ} {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i : Fin n, |x i| ≤ R) :
    |MvPolynomial.eval x (toMvPoly c) - MvPolynomial.eval x (toMvPoly c₀)| ≤
      ((monomialIndex n d).card : ℝ) * R ^ d * ‖c - c₀‖ := by
  rw [eval_toMvPoly, eval_toMvPoly, ← Finset.sum_sub_distrib]
  calc |∑ α : monomialIndex n d,
          (c.ofLp α * ∏ i : Fin n, (x i) ^ (α.1 i) -
            c₀.ofLp α * ∏ i : Fin n, (x i) ^ (α.1 i))|
      ≤ ∑ α : monomialIndex n d,
          |c.ofLp α * ∏ i : Fin n, (x i) ^ (α.1 i) -
            c₀.ofLp α * ∏ i : Fin n, (x i) ^ (α.1 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : monomialIndex n d, R ^ d * ‖c - c₀‖ := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [← sub_mul, abs_mul]
        have hcoord : |c.ofLp α - c₀.ofLp α| ≤ ‖c - c₀‖ := by
          have := PiLp.norm_apply_le (c - c₀) α
          simpa [Real.norm_eq_abs] using this
        have hmon : |∏ i : Fin n, (x i) ^ (α.1 i)| ≤ R ^ d := by
          rw [Finset.abs_prod]
          calc ∏ i : Fin n, |(x i) ^ (α.1 i)|
              = ∏ i : Fin n, |x i| ^ (α.1 i) := by simp [abs_pow]
            _ ≤ ∏ i : Fin n, R ^ (α.1 i) := by
                refine Finset.prod_le_prod (fun i _ => pow_nonneg (abs_nonneg _) _) fun i _ => ?_
                exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
            _ = R ^ (∑ i : Fin n, α.1 i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ R ^ d := pow_le_pow_right₀ hR (mem_monomialIndex_iff.mp α.2)
        have hprod_nn : 0 ≤ |∏ i : Fin n, (x i) ^ (α.1 i)| := abs_nonneg _
        calc |c.ofLp α - c₀.ofLp α| * |∏ i : Fin n, (x i) ^ (α.1 i)|
            ≤ ‖c - c₀‖ * R ^ d := mul_le_mul hcoord hmon hprod_nn (norm_nonneg _)
          _ = R ^ d * ‖c - c₀‖ := mul_comm _ _
    _ = ((monomialIndex n d).card : ℝ) * R ^ d * ‖c - c₀‖ := by
        simp [mul_assoc]

/-! ### Univariate line restriction and root counting via IVT -/

private noncomputable def linePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin n => Polynomial.C (u i) * Polynomial.X) p

private lemma eval_linePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) (t : ℝ) :
    (linePoly p u).eval t = MvPolynomial.eval (fun i : Fin n => t * u i) p := by
  dsimp [linePoly]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.eval_X, hp]
    ring

private lemma aeval_complex_linePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePoly p u) =
      MvPolynomial.aeval (fun i : Fin n => z * (u i : ℂ)) p := by
  dsimp [linePoly]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X, hp]
    have hcoe : algebraMap ℝ ℂ (u i) = (u i : ℂ) := rfl
    rw [hcoe]
    ring

private lemma natDegree_linePoly_toMvPoly_le {n d : ℕ} (c : PolySpace n d) (u : Fin n → ℝ) :
    (linePoly (toMvPoly c) u).natDegree ≤ d := by
  dsimp [linePoly, toMvPoly]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun α _ => ?_
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  · have hprod : ∏ i : Fin n, (Polynomial.C (u i) * Polynomial.X) ^
        ((Finsupp.equivFunOnFinite.symm α.1) i) =
        Polynomial.C (∏ i : Fin n, (u i) ^ (α.1 i)) * Polynomial.X ^ (∑ i : Fin n, α.1 i) := by
      simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (mem_monomialIndex_iff.mp α.2)
  · intro _; simp

/-- If a nonzero real polynomial `q` of degree at most `m` changes sign strictly across `m`
adjacent intervals defined by `t : Fin (m + 1) → ℝ` (`StrictMono t`), then every complex root
of `q` is real and every real root lies strictly in `(t 0, t m)`. -/
private lemma all_complex_roots_real_and_bounded_of_sign_changes
    {q : Polynomial ℝ} {m : ℕ} (hm : q.natDegree ≤ m) (hq0 : q ≠ 0)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (hsign : ∀ j : Fin m, q.eval (t j.castSucc) * q.eval (t j.succ) < 0) :
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z.im = 0) ∧
    (∀ x : ℝ, q.eval x = 0 → t 0 < x ∧ x < t ⟨m, Nat.lt_succ_self m⟩) := by
  have hex_root : ∀ j : Fin m, ∃ r : ℝ, t j.castSucc < r ∧ r < t j.succ ∧ q.eval r = 0 := by
    intro j
    have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x : ℝ => q.eval x) (Set.Icc (t j.castSucc) (t j.succ)) :=
      q.continuous.continuousOn
    have hprod := hsign j
    have h0_mem : ∃ r ∈ Set.Icc (t j.castSucc) (t j.succ), q.eval r = 0 := by
      by_cases hpos : 0 < q.eval (t j.castSucc)
      · have hneg : q.eval (t j.succ) < 0 := by nlinarith
        exact intermediate_value_Icc' hlt.le hcont ⟨hneg.le, hpos.le⟩
      · push Not at hpos
        have hneg : q.eval (t j.castSucc) < 0 := by
          rcases lt_or_eq_of_le hpos with h | h
          · exact h
          · exfalso; rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
        have hpos2 : 0 < q.eval (t j.succ) := by nlinarith
        exact intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos2.le⟩
    rcases h0_mem with ⟨r, hrIcc, hr0⟩
    have hne1 : r ≠ t j.castSucc := by
      intro heq; rw [heq] at hr0; rw [hr0, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hne2 : r ≠ t j.succ := by
      intro heq; rw [heq] at hr0; rw [hr0, mul_zero] at hprod; exact lt_irrefl 0 hprod
    exact ⟨r, lt_of_le_of_ne hrIcc.1 hne1.symm, lt_of_le_of_ne hrIcc.2 hne2, hr0⟩
  choose r hr_gt hr_lt hr_zero using hex_root
  have hr_strict : StrictMono r := by
    intro i j hij
    have hle : t i.succ ≤ t j.castSucc := by
      apply ht.monotone
      change (i : ℕ) + 1 ≤ (j : ℕ)
      exact hij
    exact lt_trans (hr_lt i) (lt_of_le_of_lt hle (hr_gt j))
  let qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hqC_ne : qC ≠ 0 := by
    intro h0
    apply hq0
    exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa [qC] using h0)
  let S : Finset ℂ := Finset.univ.image (fun j : Fin m => (r j : ℂ))
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact hr_strict.injective (Complex.ofReal_injective hij)
  have hS_sub : S ⊆ qC.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hqC_ne, Polynomial.IsRoot.def]
    have h1 : qC.eval (r j : ℂ) = ((q.eval (r j) : ℝ) : ℂ) := by
      have h := Polynomial.aeval_algebraMap_apply ℂ (r j) q
      simpa [qC, Polynomial.aeval_def, Polynomial.eval_map] using h
    rw [h1, hr_zero j, Complex.ofReal_zero]
  have hcard_le : qC.roots.toFinset.card ≤ S.card := by
    calc qC.roots.toFinset.card
        ≤ qC.roots.card := Multiset.toFinset_card_le _
      _ ≤ qC.natDegree := Polynomial.card_roots' qC
      _ ≤ q.natDegree := Polynomial.natDegree_map_le
      _ ≤ m := hm
      _ = S.card := hS_card.symm
  have hS_eq : S = qC.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
  have hroot_mem : ∀ z : ℂ, Polynomial.aeval z q = 0 → ∃ j : Fin m, z = (r j : ℂ) := by
    intro z hz
    have hz_root : z ∈ qC.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hqC_ne, Polynomial.IsRoot.def]
      simpa [qC, Polynomial.aeval_def, Polynomial.eval_map] using hz
    rw [← hS_eq] at hz_root
    rcases Finset.mem_image.mp hz_root with ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩
  constructor
  · intro z hz
    rcases hroot_mem z hz with ⟨j, rfl⟩
    simp
  · intro x hx
    have hxz : Polynomial.aeval (x : ℂ) q = 0 := by
      have h : Polynomial.aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
        simpa using Polynomial.aeval_algebraMap_apply ℂ x q
      rw [h, hx, Complex.ofReal_zero]
    rcases hroot_mem (x : ℂ) hxz with ⟨j, hj⟩
    have hxr : x = r j := Complex.ofReal_injective hj
    rw [hxr]
    constructor
    · exact lt_of_le_of_lt (ht.monotone (Fin.zero_le j.castSucc)) (hr_gt j)
    · exact lt_of_lt_of_le (hr_lt j) (ht.monotone (by change (j : ℕ) + 1 ≤ m; exact j.isLt))

/-! ### Part 1a: `Even d` implies nonempty interior -/

private lemma nonempty_interior_of_zero {n : ℕ} :
    (interior (boundedRealZeroSet n 0)).Nonempty := by
  let c₀ : PolySpace n 0 := ofMvPoly (MvPolynomial.C (1 : ℝ))
  have hc₀_poly : toMvPoly c₀ = MvPolynomial.C (1 : ℝ) :=
    toMvPoly_ofMvPoly (by simp)
  let δ : ℝ := 1 / (2 * (((monomialIndex n 0).card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨c₀, mem_interior.mpr ⟨Metric.ball c₀ δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩⟩
  intro c hc
  have hdist : ‖c - c₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
  have hbound := eval_toMvPoly_sub_bound c c₀ (x := 0) (R := 1) le_rfl (fun _ => by simp)
  rw [hc₀_poly, MvPolynomial.eval_C, one_pow, mul_one] at hbound
  have hsmall : ((monomialIndex n 0).card : ℝ) * ‖c - c₀‖ < 1 / 2 := by
    have h1 : ((monomialIndex n 0).card : ℝ) * ‖c - c₀‖ <
        (((monomialIndex n 0).card : ℝ) + 1) * δ := by
      have hcard_lt : ((monomialIndex n 0).card : ℝ) < ((monomialIndex n 0).card : ℝ) + 1 := by
        linarith
      calc ((monomialIndex n 0).card : ℝ) * ‖c - c₀‖
          ≤ ((monomialIndex n 0).card : ℝ) * δ :=
            mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
        _ < (((monomialIndex n 0).card : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hcard_lt hδ_pos
    have h2 : (((monomialIndex n 0).card : ℝ) + 1) * δ = 1 / 2 := by
      dsimp [δ]; field_simp
    linarith
  have heval0 : 0 < MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c) := by
    linarith [(abs_lt.mp (lt_of_le_of_lt hbound hsmall)).1]
  have hdeg0 : (toMvPoly c).totalDegree = 0 := Nat.eq_zero_of_le_zero (totalDegree_toMvPoly_le c)
  have hconst : toMvPoly c = MvPolynomial.C (MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c)) := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0]
    simp
  refine ⟨⟨ne_of_gt heval0, ?_⟩, ?_⟩
  · intro u z hz
    rw [hconst, MvPolynomial.aeval_C] at hz
    exact absurd (Complex.ofReal_eq_zero.mp hz) (ne_of_gt heval0)
  · have hempty : {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x.ofLp (toMvPoly c) = 0} = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      change MvPolynomial.eval x.ofLp (toMvPoly c) ≠ 0
      rw [hconst, MvPolynomial.eval_C]
      exact ne_of_gt heval0
    rw [hempty]
    exact Bornology.isBounded_empty

private lemma aeval_zero_complex {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (0 : Fin n → ℂ) p = (MvPolynomial.eval (0 : Fin n → ℝ) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
  | mul_X p i hp => simp

private lemma nonempty_interior_of_even {n d : ℕ} (hn : 1 ≤ n) (hd : Even d) :
    (interior (boundedRealZeroSet n d)).Nonempty := by
  rcases hd with ⟨k, rfl⟩
  have heq_2k : k + k = 2 * k := by omega
  rw [heq_2k]
  cases k with
  | zero => exact nonempty_interior_of_zero
  | succ k' =>
    set k : ℕ := k' + 1
    let p₀ : MvPolynomial (Fin n) ℝ :=
      ∏ j ∈ Finset.Icc 1 k, (MvPolynomial.C ((j : ℝ) ^ 2) - ∑ i : Fin n, MvPolynomial.X i ^ 2)
    have hp₀_deg : p₀.totalDegree ≤ 2 * k := by
      dsimp [p₀]
      have hfac : ∀ j ∈ Finset.Icc 1 k,
          (MvPolynomial.C ((j : ℝ) ^ 2) - ∑ i : Fin n, MvPolynomial.X i ^ 2).totalDegree ≤ 2 := by
        intro j _
        refine le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (by rw [MvPolynomial.totalDegree_C]; omega) ?_)
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        rw [MvPolynomial.totalDegree_X]
      exact le_trans (MvPolynomial.totalDegree_finsetProd _ _) <|
        le_trans (Finset.sum_le_sum hfac) (by simp [Nat.mul_comm])
    let c₀ : PolySpace n (2 * k) := ofMvPoly p₀
    have hc₀_poly : toMvPoly c₀ = p₀ := toMvPoly_ofMvPoly hp₀_deg
    let t : Fin (2 * k + 1) → ℝ := fun m =>
      if (m : ℕ) < k then -(((k - (m : ℕ) : ℕ) : ℝ) + 1 / 2)
      else if (m : ℕ) = k then 0
      else (((m : ℕ) - k : ℕ) : ℝ) + 1 / 2
    have ht_strict : StrictMono t := by
      intro a b hab
      have hab' : (a : ℕ) < (b : ℕ) := hab
      dsimp [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · have hcast : ((k - (b : ℕ) : ℕ) : ℝ) < ((k - (a : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_lt_sub_left h1 hab'
        linarith
      · have hpos : (0 : ℝ) ≤ ((k - (a : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · have hpos1 : (0 : ℝ) ≤ ((k - (a : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpos2 : (0 : ℝ) ≤ (((b : ℕ) - k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · omega
      · omega
      · have hpos2 : (0 : ℝ) ≤ (((b : ℕ) - k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · omega
      · omega
      · have hcast : (((a : ℕ) - k : ℕ) : ℝ) < (((b : ℕ) - k : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_lt_sub_right (by omega) hab'
        linarith
    let distK : Fin (2 * k + 1) → ℕ := fun m =>
      if (m : ℕ) ≤ k then k - (m : ℕ) else (m : ℕ) - k
    let val : Fin (2 * k + 1) → ℝ := fun m =>
      ∏ j ∈ Finset.Icc 1 k, ((j : ℝ) ^ 2 - (t m) ^ 2)
    have hval_sign : ∀ m : Fin (2 * k + 1), 0 < (-1 : ℝ) ^ (distK m) * val m := by
      intro m
      let s : ℕ := distK m
      have hs_le : s ≤ k := by dsimp [s, distK]; split_ifs <;> omega
      have htsq : (t m) ^ 2 = if s = 0 then 0 else ((s : ℝ) + 1 / 2) ^ 2 := by
        by_cases hlt : (m : ℕ) < k
        · have hs_eq : s = k - (m : ℕ) := by dsimp [s, distK]; rw [if_pos (le_of_lt hlt)]
          have hs_ne : s ≠ 0 := by omega
          have htm : t m = -(((s : ℝ) + 1 / 2)) := by dsimp [t]; rw [if_pos hlt, hs_eq]
          rw [htm, if_neg hs_ne]; ring
        · by_cases heq : (m : ℕ) = k
          · have hs_eq : s = 0 := by dsimp [s, distK]; rw [if_pos (le_of_eq heq)]; omega
            have htm : t m = 0 := by dsimp [t]; rw [if_neg hlt, if_pos heq]
            rw [htm, if_pos hs_eq]; ring
          · have hgt : k < (m : ℕ) := by omega
            have hs_eq : s = (m : ℕ) - k := by
              dsimp [s, distK]; rw [if_neg (not_le.mpr hgt)]
            have hs_ne : s ≠ 0 := by omega
            have htm : t m = (s : ℝ) + 1 / 2 := by
              dsimp [t]; rw [if_neg hlt, if_neg heq, hs_eq]
            rw [htm, if_neg hs_ne]
      have hsplit : Finset.Icc 1 k = Finset.Icc 1 s ∪ Finset.Icc (s + 1) k := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) k) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      have hcard_s : (Finset.Icc 1 s).card = s := by simp
      have hval_eq : (-1 : ℝ) ^ s * val m =
          (∏ j ∈ Finset.Icc 1 s, ((t m) ^ 2 - (j : ℝ) ^ 2)) *
          (∏ j ∈ Finset.Icc (s + 1) k, ((j : ℝ) ^ 2 - (t m) ^ 2)) := by
        dsimp [val]
        rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
        congr 1
        have hneg : ∏ j ∈ Finset.Icc 1 s, ((t m) ^ 2 - (j : ℝ) ^ 2) =
            ∏ j ∈ Finset.Icc 1 s, (-1 : ℝ) * ((j : ℝ) ^ 2 - (t m) ^ 2) := by
          refine Finset.prod_congr rfl fun j _ => by ring
        rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard_s]
      rw [hval_eq]
      refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
      · simp only [Finset.mem_Icc] at hj
        have hs_ne : s ≠ 0 := by omega
        rw [htsq, if_neg hs_ne]
        have hj_le : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hj.2
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      · simp only [Finset.mem_Icc] at hj
        rw [htsq]
        split_ifs with hs0
        · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
          nlinarith
        · have hjs : (s : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.1
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
    have hval_ne : ∀ m : Fin (2 * k + 1), 0 < |val m| := by
      intro m
      have h := hval_sign m
      have hne : val m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
      exact abs_pos.mpr hne
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun m : Fin (2 * k + 1) => |val m|)
    have hη_pos : 0 < η := by
      dsimp [η]
      rw [Finset.lt_inf'_iff]
      intro m _
      exact hval_ne m
    have hη_le : ∀ m : Fin (2 * k + 1), η ≤ |val m| := fun m =>
      Finset.inf'_le (fun m : Fin (2 * k + 1) => |val m|) (Finset.mem_univ m)
    let R : ℝ := (k : ℝ) + 1
    have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith
    have ht_bound : ∀ m : Fin (2 * k + 1), |t m| ≤ R := by
      intro m
      dsimp [t, R]
      split_ifs with h1 h2
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        have : ((k - (m : ℕ) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k m
        linarith
      · rw [abs_zero]; linarith
      · rw [abs_of_nonneg (by positivity)]
        have : (((m : ℕ) - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (m : ℕ) - k ≤ k by omega)
        linarith
    let δ : ℝ := η / (2 * (((monomialIndex n (2 * k)).card : ℝ) + 1) * R ^ (2 * k))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨c₀, mem_interior.mpr
      ⟨Metric.ball c₀ δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩⟩
    intro c hc
    have hdist : ‖c - c₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have heval_p₀ : ∀ (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
        ∀ m : Fin (2 * k + 1), MvPolynomial.eval (fun i => t m * u.ofLp i) p₀ = val m := by
      intro u hu m
      dsimp [p₀, val]
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, MvPolynomial.eval_C, map_sum]
      have hsum_sq : ∑ i : Fin n, MvPolynomial.eval (fun r => t m * u.ofLp r) (MvPolynomial.X i ^ 2) =
          (t m) ^ 2 := by
        have h1 : ∑ i : Fin n, (t m * u.ofLp i) ^ 2 = (t m) ^ 2 * ∑ i : Fin n, (u.ofLp i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        have h2 : ∑ i : Fin n, (u.ofLp i) ^ 2 = 1 := by
          have hnsq := EuclideanSpace.norm_sq_eq u
          rw [hu, one_pow] at hnsq
          simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
        simp [h1, h2]
      rw [hsum_sq]
    have hsign_c : ∀ (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
        ∀ m : Fin (2 * k + 1),
          0 < (-1 : ℝ) ^ (distK m) * MvPolynomial.eval (fun i => t m * u.ofLp i) (toMvPoly c) := by
      intro u hu m
      have hcoord : ∀ i : Fin n, |t m * u.ofLp i| ≤ R := by
        intro i
        rw [abs_mul]
        have hui : |u.ofLp i| ≤ 1 := by
          have := PiLp.norm_apply_le u i
          simpa [Real.norm_eq_abs, hu] using this
        calc |t m| * |u.ofLp i| ≤ |t m| * 1 := mul_le_mul_of_nonneg_left hui (abs_nonneg _)
          _ = |t m| := mul_one _
          _ ≤ R := ht_bound m
      have hbd := eval_toMvPoly_sub_bound c c₀ hR_ge1 hcoord
      rw [hc₀_poly, heval_p₀ u hu m] at hbd
      have hsmall : ((monomialIndex n (2 * k)).card : ℝ) * R ^ (2 * k) * ‖c - c₀‖ < η := by
        have h1 : ((monomialIndex n (2 * k)).card : ℝ) * R ^ (2 * k) * ‖c - c₀‖ <
            (((monomialIndex n (2 * k)).card : ℝ) + 1) * R ^ (2 * k) * δ := by
          have hcard_lt : ((monomialIndex n (2 * k)).card : ℝ) <
              ((monomialIndex n (2 * k)).card : ℝ) + 1 := by linarith
          have hRp : 0 < R ^ (2 * k) := by positivity
          calc ((monomialIndex n (2 * k)).card : ℝ) * R ^ (2 * k) * ‖c - c₀‖
              ≤ ((monomialIndex n (2 * k)).card : ℝ) * R ^ (2 * k) * δ := by gcongr
            _ < (((monomialIndex n (2 * k)).card : ℝ) + 1) * R ^ (2 * k) * δ := by gcongr
        have h2 : (((monomialIndex n (2 * k)).card : ℝ) + 1) * R ^ (2 * k) * δ = η / 2 := by
          dsimp [δ]; field_simp
        linarith
      have hlt_abs : |MvPolynomial.eval (fun i => t m * u.ofLp i) (toMvPoly c) - val m| < |val m| :=
        lt_of_le_of_lt hbd (lt_of_lt_of_le hsmall (hη_le m))
      have hsig := hval_sign m
      have hpow_abs : |(-1 : ℝ) ^ (distK m)| = 1 := by simp
      have hdiff_mul : |(-1 : ℝ) ^ (distK m) *
            MvPolynomial.eval (fun i => t m * u.ofLp i) (toMvPoly c) -
            (-1 : ℝ) ^ (distK m) * val m| < (-1 : ℝ) ^ (distK m) * val m := by
        rw [← mul_sub, abs_mul, hpow_abs, one_mul]
        have habs_eq : |val m| = (-1 : ℝ) ^ (distK m) * val m := by
          rw [← abs_of_pos hsig, abs_mul, hpow_abs, one_mul]
        rwa [← habs_eq]
      linarith [(abs_lt.mp hdiff_mul).1]
    have hunit_roots : ∀ (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
        (∀ z : ℂ, Polynomial.aeval z (linePoly (toMvPoly c) u.ofLp) = 0 → z.im = 0) ∧
        (∀ x : ℝ, (linePoly (toMvPoly c) u.ofLp).eval x = 0 →
          t 0 < x ∧ x < t ⟨2 * k, Nat.lt_succ_self (2 * k)⟩) := by
      intro u hu
      have hq_ne : linePoly (toMvPoly c) u.ofLp ≠ 0 := by
        intro h0
        have hpos := hsign_c u hu ⟨k, by omega⟩
        have hev : (linePoly (toMvPoly c) u.ofLp).eval (t ⟨k, by omega⟩) =
            MvPolynomial.eval (fun i => t ⟨k, by omega⟩ * u.ofLp i) (toMvPoly c) :=
          eval_linePoly (toMvPoly c) u.ofLp _
        rw [h0, Polynomial.eval_zero] at hev
        rw [← hev, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      refine all_complex_roots_real_and_bounded_of_sign_changes
        (natDegree_linePoly_toMvPoly_le c u.ofLp) hq_ne ht_strict ?_
      intro j
      rw [eval_linePoly, eval_linePoly]
      have h1 := hsign_c u hu j.castSucc
      have h2 := hsign_c u hu j.succ
      have hprod_pos : 0 < ((-1 : ℝ) ^ (distK j.castSucc) * (-1 : ℝ) ^ (distK j.succ)) *
          (MvPolynomial.eval (fun i => t j.castSucc * u.ofLp i) (toMvPoly c) *
           MvPolynomial.eval (fun i => t j.succ * u.ofLp i) (toMvPoly c)) := by
        have := mul_pos h1 h2
        linarith
      have hparity : (-1 : ℝ) ^ (distK j.castSucc) * (-1 : ℝ) ^ (distK j.succ) = -1 := by
        rw [← pow_add]
        have hodd : Odd (distK j.castSucc + distK j.succ) := by
          dsimp [distK]
          split_ifs with ha hb
          · refine ⟨k - (j : ℕ) - 1, ?_⟩; omega
          · refine ⟨0, ?_⟩; omega
          · omega
          · refine ⟨(j : ℕ) - k, ?_⟩; omega
        exact hodd.neg_one_pow
      rw [hparity] at hprod_pos
      linarith
    have heval0_pos : 0 < MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c) := by
      have hn_pos : 0 < n := by omega
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have h := hsign_c e₀ he₀_norm ⟨k, by omega⟩
      have htk : t ⟨k, by omega⟩ = 0 := by simp [t]
      have hdk : distK ⟨k, by omega⟩ = 0 := by simp [distK]
      rw [hdk, pow_zero, one_mul, htk] at h
      simpa [Pi.zero_def] using h
    refine ⟨⟨ne_of_gt heval0_pos, ?_⟩, ?_⟩
    · intro u z hz
      let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
      by_cases hu0 : uE = 0
      · have hu_zero : u = 0 := by
          ext i
          have := congrFun (congrArg WithLp.ofLp hu0) i
          simpa [uE] using this
        rw [hu_zero] at hz
        have hzero : (fun i : Fin n => z * ((0 : Fin n → ℝ) i : ℂ)) = 0 := by
          ext i; simp
        rw [hzero, aeval_zero_complex] at hz
        exact absurd (Complex.ofReal_eq_zero.mp hz) (ne_of_gt heval0_pos)
      · have hnorm_pos : 0 < ‖uE‖ := norm_pos_iff.mpr hu0
        let vE : EuclideanSpace ℝ (Fin n) := (‖uE‖⁻¹) • uE
        have hvE_norm : ‖vE‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hz' : Polynomial.aeval (z * (‖uE‖ : ℂ)) (linePoly (toMvPoly c) vE.ofLp) = 0 := by
          rw [aeval_complex_linePoly]
          have hfun : (fun i : Fin n => z * (‖uE‖ : ℂ) * (vE.ofLp i : ℂ)) =
              (fun i : Fin n => z * (u i : ℂ)) := by
            ext i
            have hne : (‖uE‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
            have hvi : (vE.ofLp i : ℂ) = (‖uE‖ : ℂ)⁻¹ * (u i : ℂ) := by
              simp only [vE, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
                Complex.ofReal_inv]
              rfl
            rw [hvi]
            field_simp
          rw [hfun]
          exact hz
        have him : (z * (‖uE‖ : ℂ)).im = 0 := (hunit_roots vE hvE_norm).1 _ hz'
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
        exact (mul_eq_zero.mp him).resolve_right (ne_of_gt hnorm_pos)
    · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
      refine ⟨R, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hx0 : x = 0
      · rw [hx0, norm_zero]; positivity
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let vE : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x
        have hvE_norm : ‖vE‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hroot : (linePoly (toMvPoly c) vE.ofLp).eval ‖x‖ = 0 := by
          rw [eval_linePoly]
          have heq : (fun i : Fin n => ‖x‖ * vE.ofLp i) = x.ofLp := by
            ext i
            simp only [vE, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            field_simp [ne_of_gt hnorm_pos]
          rw [heq]
          exact hx
        have hlt := ((hunit_roots vE hvE_norm).2 ‖x‖ hroot).2
        have ht_end : t ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ ≤ R :=
          le_trans (le_abs_self _) (ht_bound _)
        exact le_of_lt (lt_of_lt_of_le hlt ht_end)

/-! ### Part 1b: `n = 1` implies nonempty interior (for any `d`) -/

private lemma nonempty_interior_of_n_eq_one {d : ℕ} :
    (interior (boundedRealZeroSet 1 d)).Nonempty := by
  cases d with
  | zero => exact nonempty_interior_of_zero
  | succ d' =>
    set d : ℕ := d' + 1
    let p₀ : MvPolynomial (Fin 1) ℝ :=
      ∏ j ∈ Finset.Icc 1 d, (MvPolynomial.X 0 - MvPolynomial.C (j : ℝ))
    have hp₀_deg : p₀.totalDegree ≤ d := by
      dsimp [p₀]
      have hfac : ∀ j ∈ Finset.Icc 1 d,
          (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C (j : ℝ)).totalDegree ≤ 1 := fun j _ => by
        refine le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        rw [MvPolynomial.totalDegree_X]
      exact le_trans (MvPolynomial.totalDegree_finsetProd _ _) <|
        le_trans (Finset.sum_le_sum hfac) (by simp)
    let c₀ : PolySpace 1 d := ofMvPoly p₀
    have hc₀_poly : toMvPoly c₀ = p₀ := toMvPoly_ofMvPoly hp₀_deg
    let t : Fin (d + 1) → ℝ := fun m =>
      if (m : ℕ) = 0 then 0 else ((m : ℕ) : ℝ) + 1 / 2
    have ht_strict : StrictMono t := by
      intro a b hab
      have hab' : (a : ℕ) < (b : ℕ) := hab
      dsimp [t]
      split_ifs with ha hb
      · omega
      · have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b; linarith
      · omega
      · have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab'
        linarith
    let val : Fin (d + 1) → ℝ := fun m => ∏ j ∈ Finset.Icc 1 d, (t m - (j : ℝ))
    have hval_sign : ∀ m : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - (m : ℕ)) * val m := by
      intro m
      have hm_le : (m : ℕ) ≤ d := Nat.le_of_lt_succ m.isLt
      have hsplit : Finset.Icc 1 d = Finset.Icc 1 (m : ℕ) ∪ Finset.Icc ((m : ℕ) + 1) d := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m : ℕ)) (Finset.Icc ((m : ℕ) + 1) d) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      have hcard_hi : (Finset.Icc ((m : ℕ) + 1) d).card = d - (m : ℕ) := by
        simp [Nat.card_Icc]
      have hval_eq : (-1 : ℝ) ^ (d - (m : ℕ)) * val m =
          (∏ j ∈ Finset.Icc 1 (m : ℕ), (t m - (j : ℝ))) *
          (∏ j ∈ Finset.Icc ((m : ℕ) + 1) d, ((j : ℝ) - t m)) := by
        dsimp [val]
        rw [hsplit, Finset.prod_union hdisj, mul_left_comm]
        congr 1
        have hneg : ∏ j ∈ Finset.Icc ((m : ℕ) + 1) d, ((j : ℝ) - t m) =
            ∏ j ∈ Finset.Icc ((m : ℕ) + 1) d, (-1 : ℝ) * (t m - (j : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ => by ring
        rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard_hi]
      rw [hval_eq]
      refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
      · simp only [Finset.mem_Icc] at hj
        have hm_ne : (m : ℕ) ≠ 0 := by omega
        dsimp [t]
        rw [if_neg hm_ne]
        have hj_le : (j : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hj.2
        linarith
      · simp only [Finset.mem_Icc] at hj
        dsimp [t]
        split_ifs with hm0
        · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
          linarith
        · have hjm : ((m : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.1
          linarith
    have hval_ne : ∀ m : Fin (d + 1), 0 < |val m| := fun m => by
      have h := hval_sign m
      exact abs_pos.mpr fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun m : Fin (d + 1) => |val m|)
    have hη_pos : 0 < η := by
      dsimp [η]; rw [Finset.lt_inf'_iff]; intro m _; exact hval_ne m
    have hη_le : ∀ m : Fin (d + 1), η ≤ |val m| := fun m =>
      Finset.inf'_le (fun m : Fin (d + 1) => |val m|) (Finset.mem_univ m)
    let R : ℝ := (d : ℝ) + 1
    have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith
    have ht_bound : ∀ m : Fin (d + 1), |t m| ≤ R := by
      intro m
      dsimp [t, R]
      split_ifs
      · rw [abs_zero]; linarith
      · rw [abs_of_nonneg (by positivity)]
        have : ((m : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
        linarith
    let δ : ℝ := η / (2 * (((monomialIndex 1 d).card : ℝ) + 1) * R ^ d)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨c₀, mem_interior.mpr
      ⟨Metric.ball c₀ δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩⟩
    intro c hc
    have hdist : ‖c - c₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have hsign_c : ∀ m : Fin (d + 1),
        0 < (-1 : ℝ) ^ (d - (m : ℕ)) * MvPolynomial.eval (fun _ : Fin 1 => t m) (toMvPoly c) := by
      intro m
      have hbd := eval_toMvPoly_sub_bound c c₀ (x := fun _ : Fin 1 => t m) hR_ge1
        (fun _ => ht_bound m)
      have hp₀_val : MvPolynomial.eval (fun _ : Fin 1 => t m) p₀ = val m := by
        dsimp [p₀, val]; rw [map_prod]; simp
      rw [hc₀_poly, hp₀_val] at hbd
      have hsmall : ((monomialIndex 1 d).card : ℝ) * R ^ d * ‖c - c₀‖ < η := by
        have h1 : ((monomialIndex 1 d).card : ℝ) * R ^ d * ‖c - c₀‖ <
            (((monomialIndex 1 d).card : ℝ) + 1) * R ^ d * δ := by
          have hcard_lt : ((monomialIndex 1 d).card : ℝ) < ((monomialIndex 1 d).card : ℝ) + 1 := by
            linarith
          have hRp : 0 < R ^ d := by positivity
          calc ((monomialIndex 1 d).card : ℝ) * R ^ d * ‖c - c₀‖
              ≤ ((monomialIndex 1 d).card : ℝ) * R ^ d * δ := by gcongr
            _ < (((monomialIndex 1 d).card : ℝ) + 1) * R ^ d * δ := by gcongr
        have h2 : (((monomialIndex 1 d).card : ℝ) + 1) * R ^ d * δ = η / 2 := by
          dsimp [δ]; field_simp
        linarith
      have hlt_abs : |MvPolynomial.eval (fun _ : Fin 1 => t m) (toMvPoly c) - val m| < |val m| :=
        lt_of_le_of_lt hbd (lt_of_lt_of_le hsmall (hη_le m))
      have hsig := hval_sign m
      have hpow_abs : |(-1 : ℝ) ^ (d - (m : ℕ))| = 1 := by simp
      have hdiff_mul : |(-1 : ℝ) ^ (d - (m : ℕ)) *
            MvPolynomial.eval (fun _ : Fin 1 => t m) (toMvPoly c) -
            (-1 : ℝ) ^ (d - (m : ℕ)) * val m| < (-1 : ℝ) ^ (d - (m : ℕ)) * val m := by
        rw [← mul_sub, abs_mul, hpow_abs, one_mul]
        have habs_eq : |val m| = (-1 : ℝ) ^ (d - (m : ℕ)) * val m := by
          rw [← abs_of_pos hsig, abs_mul, hpow_abs, one_mul]
        rwa [← habs_eq]
      linarith [(abs_lt.mp hdiff_mul).1]
    let u₁ : Fin 1 → ℝ := fun _ => 1
    let q : Polynomial ℝ := linePoly (toMvPoly c) u₁
    have hq_eval : ∀ x : ℝ, q.eval x = MvPolynomial.eval (fun _ : Fin 1 => x) (toMvPoly c) := by
      intro x; simp [q, u₁, eval_linePoly]
    have heval0_ne : MvPolynomial.eval (0 : Fin 1 → ℝ) (toMvPoly c) ≠ 0 := by
      have h := hsign_c 0
      have ht0 : t 0 = 0 := by simp [t]
      rw [ht0] at h
      intro h0
      have h0' : MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) (toMvPoly c) = 0 := h0
      rw [h0', mul_zero] at h
      exact lt_irrefl 0 h
    have hq_ne : q ≠ 0 := by
      intro h0
      have h := hq_eval 0
      rw [h0, Polynomial.eval_zero] at h
      exact heval0_ne h.symm
    have hq_roots := all_complex_roots_real_and_bounded_of_sign_changes
      (natDegree_linePoly_toMvPoly_le c u₁) hq_ne ht_strict (by
        intro j
        rw [hq_eval, hq_eval]
        have h1 := hsign_c j.castSucc
        have h2 := hsign_c j.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
        have hprod_pos : 0 < ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ (d - ((j : ℕ) + 1))) *
            (MvPolynomial.eval (fun _ : Fin 1 => t j.castSucc) (toMvPoly c) *
             MvPolynomial.eval (fun _ : Fin 1 => t j.succ) (toMvPoly c)) := by
          have := mul_pos h1 h2
          linarith
        have hparity : (-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ (d - ((j : ℕ) + 1)) = -1 := by
          rw [← pow_add]
          have hodd : Odd (d - (j : ℕ) + (d - ((j : ℕ) + 1))) := by
            refine ⟨d - (j : ℕ) - 1, ?_⟩
            omega
          exact hodd.neg_one_pow
        rw [hparity] at hprod_pos
        linarith)
    refine ⟨⟨heval0_ne, ?_⟩, ?_⟩
    · intro u z hz
      by_cases hu0 : u 0 = 0
      · have huz : (fun i : Fin 1 => z * (u i : ℂ)) = 0 := by
          ext i
          fin_cases i
          simp [hu0]
        rw [huz, aeval_zero_complex] at hz
        exact absurd (Complex.ofReal_eq_zero.mp hz) heval0_ne
      · have hz' : Polynomial.aeval (z * (u 0 : ℂ)) q = 0 := by
          dsimp [q, u₁]
          rw [aeval_complex_linePoly]
          convert hz using 2
          ext i
          fin_cases i
          simp
        have him := hq_roots.1 _ hz'
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
        exact (mul_eq_zero.mp him).resolve_right hu0
    · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
      refine ⟨R, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_root : q.eval (x.ofLp 0) = 0 := by
        rw [hq_eval]
        have heq : (fun _ : Fin 1 => x.ofLp 0) = x.ofLp := by
          ext i; fin_cases i; rfl
        rw [heq]
        exact hx
      have hbounds := hq_roots.2 (x.ofLp 0) hx_root
      have ht0 : t 0 = 0 := by simp [t]
      have htd : t ⟨d, Nat.lt_succ_self d⟩ ≤ R := le_trans (le_abs_self _) (ht_bound _)
      have hx_norm : ‖x‖ = |x.ofLp 0| := by
        have hsq := EuclideanSpace.norm_sq_eq x
        rw [Fin.sum_univ_one] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0), sq_abs (x.ofLp 0)]
      rw [hx_norm, abs_of_pos (by linarith [hbounds.1])]
      linarith [hbounds.2]

/-! ### Part 2: `n ≥ 2` and `Odd d` implies empty interior -/

private lemma eval_smul_homogeneous {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (r : ℝ) (u : Fin n → ℝ) :
    MvPolynomial.eval (fun i : Fin n => r * u i) p = r ^ k * MvPolynomial.eval u p := by
  have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (MvPolynomial.coeff s p) :=
    p.as_sum
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => by simp),
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  have hdeg : ∑ i : Fin n, s i = k := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hprod : (∏ i : Fin n, (r * u i) ^ (s i)) = r ^ k * (∏ i : Fin n, (u i) ^ (s i)) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma unbounded_of_homogeneousComponent_ne_zero {n d : ℕ} (hn : 2 ≤ n) (hd : Odd d)
    {p : MvPolynomial (Fin n) ℝ} (hp_deg : p.totalDegree ≤ d)
    (hpd_ne : MvPolynomial.homogeneousComponent d p ≠ 0) :
    ¬ Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x.ofLp p = 0} := by
  let pd := MvPolynomial.homogeneousComponent d p
  have hpd_hom : pd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d p
  have hex_v : ∃ v : Fin n → ℝ, MvPolynomial.eval v pd ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpd_ne (hpd_hom.eq_zero_of_forall_eval_eq_zero hall)
  rcases hex_v with ⟨v, hv⟩
  have hd_pos : 0 < d := by rcases hd with ⟨k, rfl⟩; omega
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0] at hv
    have hzero : MvPolynomial.eval (0 : Fin n → ℝ) pd = 0 := by
      have h := eval_smul_homogeneous hpd_hom 0 (0 : Fin n → ℝ)
      have h0p : (0 : ℝ) ^ d = 0 := zero_pow (Nat.ne_of_gt hd_pos)
      simpa [h0p] using h
    exact hv hzero
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    have := congrFun (congrArg WithLp.ofLp h0) i
    simpa [vE] using this
  have hvE_norm_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let w : EuclideanSpace ℝ (Fin n) := (‖vE‖⁻¹) • vE
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvE_norm_pos.le),
      inv_mul_cancel₀ (ne_of_gt hvE_norm_pos)]
  have hw_eval : MvPolynomial.eval w.ofLp pd ≠ 0 := by
    have h := eval_smul_homogeneous hpd_hom (‖vE‖⁻¹) v
    have hweq : w.ofLp = fun i => ‖vE‖⁻¹ * v i := by ext i; simp [w, vE]
    rw [hweq, h]
    exact mul_ne_zero (pow_ne_zero d (inv_ne_zero (ne_of_gt hvE_norm_pos))) hv
  let u : EuclideanSpace ℝ (Fin n) := if 0 < MvPolynomial.eval w.ofLp pd then w else -w
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; split_ifs <;> simp [hw_norm]
  have hu_pos : 0 < MvPolynomial.eval u.ofLp pd := by
    dsimp [u]
    split_ifs with hpos
    · exact hpos
    · push Not at hpos
      have hneg : MvPolynomial.eval w.ofLp pd < 0 := lt_of_le_of_ne hpos hw_eval
      have h := eval_smul_homogeneous hpd_hom (-1) w.ofLp
      have heq : (-w).ofLp = fun i => (-1 : ℝ) * w.ofLp i := by ext i; simp
      rw [heq, h, hd.neg_one_pow]
      linarith
  have hneg_u_neg : MvPolynomial.eval (-u).ofLp pd < 0 := by
    have h := eval_smul_homogeneous hpd_hom (-1) u.ofLp
    have heq : (-u).ofLp = fun i => (-1 : ℝ) * u.ofLp i := by ext i; simp
    rw [heq, h, hd.neg_one_pow]
    linarith
  have hp_decomp : p = ∑ j ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent j p := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp_deg)) fun j hj1 hj2 => ?_
    simp only [Finset.mem_range] at hj1 hj2
    have hgt : p.totalDegree < j := by omega
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hs
    · by_contra hne
      have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : s.degree ≤ p.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hmem
      omega
    · rfl
  have heval_scale : ∀ (v₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ),
      MvPolynomial.eval (R • v₀).ofLp p =
        R ^ d * MvPolynomial.eval v₀.ofLp pd +
        ∑ j ∈ Finset.range d, R ^ j * MvPolynomial.eval v₀.ofLp (MvPolynomial.homogeneousComponent j p) := by
    intro v₀ R
    conv_lhs => rw [hp_decomp]
    rw [map_sum, Finset.sum_range_succ, add_comm]
    congr 1
    · have h := eval_smul_homogeneous hpd_hom R v₀.ofLp
      have heq : (R • v₀).ofLp = fun i => R * v₀.ofLp i := by ext i; rfl
      rw [heq]; exact h
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h := eval_smul_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j p) R v₀.ofLp
      have heq : (R • v₀).ofLp = fun i => R * v₀.ofLp i := by ext i; rfl
      rw [heq]; exact h
  let B : ℝ := ∑ j ∈ Finset.range d,
    |MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_neg : ∀ j ∈ Finset.range d,
      |MvPolynomial.eval (-u).ofLp (MvPolynomial.homogeneousComponent j p)| =
      |MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)| := by
    intro j _
    have h := eval_smul_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j p) (-1) u.ofLp
    have heq : (-u).ofLp = fun i => (-1 : ℝ) * u.ofLp i := by ext i; simp
    rw [heq, h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let R₀ : ℝ := max 1 (2 * B / MvPolynomial.eval u.ofLp pd + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hpos_large : ∀ R : ℝ, R₀ ≤ R → 0 < MvPolynomial.eval (R • u).ofLp p := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans hR₀_ge1 hR
    have hR2 : 2 * B / MvPolynomial.eval u.ofLp pd + 1 ≤ R := le_trans (le_max_right _ _) hR
    rw [heval_scale u R]
    have hsum_bd : |∑ j ∈ Finset.range d,
        R ^ j * MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)| ≤
        B * R ^ (d - 1) := by
      calc |∑ j ∈ Finset.range d,
              R ^ j * MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)|
          ≤ ∑ j ∈ Finset.range d,
              |R ^ j * MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range d,
              R ^ (d - 1) * |MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith)]
            have hjle : j ≤ d - 1 := by simp only [Finset.mem_range] at hj; omega
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hjle) (abs_nonneg _)
        _ = B * R ^ (d - 1) := by rw [← Finset.mul_sum, mul_comm]
    have hRd_eq : R ^ d = R ^ (d - 1) * R := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hRd1_pos : 0 < R ^ (d - 1) := by positivity
    have hB_lt : B < R * MvPolynomial.eval u.ofLp pd := by
      have h1 : 2 * B / MvPolynomial.eval u.ofLp pd < R := by linarith
      have h2 : 2 * B < R * MvPolynomial.eval u.ofLp pd := (div_lt_iff₀ hu_pos).mp h1
      linarith
    have hdom : B * R ^ (d - 1) < R ^ d * MvPolynomial.eval u.ofLp pd := by
      rw [hRd_eq]
      nlinarith
    linarith [(abs_le.mp hsum_bd).1]
  have hneg_large : ∀ R : ℝ, R₀ ≤ R → MvPolynomial.eval (R • (-u)).ofLp p < 0 := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans hR₀_ge1 hR
    have hR2 : 2 * B / MvPolynomial.eval u.ofLp pd + 1 ≤ R := le_trans (le_max_right _ _) hR
    rw [heval_scale (-u) R]
    have hsum_bd : |∑ j ∈ Finset.range d,
        R ^ j * MvPolynomial.eval (-u).ofLp (MvPolynomial.homogeneousComponent j p)| ≤
        B * R ^ (d - 1) := by
      calc |∑ j ∈ Finset.range d,
              R ^ j * MvPolynomial.eval (-u).ofLp (MvPolynomial.homogeneousComponent j p)|
          ≤ ∑ j ∈ Finset.range d,
              |R ^ j * MvPolynomial.eval (-u).ofLp (MvPolynomial.homogeneousComponent j p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range d,
              R ^ (d - 1) * |MvPolynomial.eval u.ofLp (MvPolynomial.homogeneousComponent j p)| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg (by linarith), hB_neg j hj]
            have hjle : j ≤ d - 1 := by simp only [Finset.mem_range] at hj; omega
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hjle) (abs_nonneg _)
        _ = B * R ^ (d - 1) := by rw [← Finset.mul_sum, mul_comm]
    have hRd_eq : R ^ d = R ^ (d - 1) * R := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    have hRd1_pos : 0 < R ^ (d - 1) := by positivity
    have hB_lt : B < R * MvPolynomial.eval u.ofLp pd := by
      have h1 : 2 * B / MvPolynomial.eval u.ofLp pd < R := by linarith
      have h2 : 2 * B < R * MvPolynomial.eval u.ofLp pd := (div_lt_iff₀ hu_pos).mp h1
      linarith
    have hdom : B * R ^ (d - 1) < R ^ d * MvPolynomial.eval u.ofLp pd := by
      rw [hRd_eq]
      nlinarith
    have hneg_eq : MvPolynomial.eval (-u).ofLp pd = -MvPolynomial.eval u.ofLp pd := by
      have h := eval_smul_homogeneous hpd_hom (-1) u.ofLp
      have heq : (-u).ofLp = fun i => (-1 : ℝ) * u.ofLp i := by ext i; simp
      rw [heq, h, hd.neg_one_pow]
      ring
    rw [hneg_eq]
    linarith [(abs_le.mp hsum_bd).2]
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))] at hbdd
  rcases hbdd with ⟨C, hC⟩
  let R : ℝ := max R₀ (max C 0 + 1)
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_trans hR₀_ge1 hR_ge)
  have hR_gt_C : C < R := by
    have : max C 0 + 1 ≤ R := le_max_right _ _
    linarith [le_max_left C 0]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have hconn : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isPreconnected_sphere hrank 0 R
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => MvPolynomial.eval x.ofLp p
  have hf_cont : Continuous f := by
    dsimp [f]
    have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (MvPolynomial.coeff s p) := p.as_sum
    have hfeq : (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval x.ofLp p) =
        fun x : EuclideanSpace ℝ (Fin n) =>
          ∑ s ∈ p.support, MvPolynomial.coeff s p * ∏ i : Fin n, (x.ofLp i) ^ (s i) := by
      ext x
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      intro _; simp
    rw [hfeq]
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    refine continuous_finsetProd _ fun i _ => ?_
    exact (PiLp.continuous_apply 2 _ i).pow (s i)
  have ha_mem : R • (-u) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le, norm_neg,
      hu_norm, mul_one]
  have hb_mem : R • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le, hu_norm,
      mul_one]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (R • (-u))) (f (R • u)) :=
    ⟨(hneg_large R hR_ge).le, (hpos_large R hR_ge).le⟩
  rcases hconn.intermediate_value ha_mem hb_mem hf_cont.continuousOn h0_mem with ⟨x, hx_sph, hx_zero⟩
  have hx_bd := hC hx_zero
  rw [Metric.mem_closedBall, dist_zero_right] at hx_bd
  rw [Metric.mem_sphere, dist_zero_right] at hx_sph
  linarith

private lemma empty_interior_of_ge_two_and_odd {n d : ℕ} (hn : 2 ≤ n) (hd : Odd d) :
    ¬ (interior (boundedRealZeroSet n d)).Nonempty := by
  rintro ⟨c, hc⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc) with ⟨δ, hδ_pos, hball⟩
  have hn0 : 0 < n := by omega
  let α_fun : Fin n → ℕ := fun i => if i = ⟨0, hn0⟩ then d else 0
  have hα_mem : α_fun ∈ monomialIndex n d := by
    rw [mem_monomialIndex_iff]
    simp [α_fun]
  let α₀ : monomialIndex n d := ⟨α_fun, hα_mem⟩
  let e₀ : PolySpace n d := EuclideanSpace.single α₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hcoeff_zero : ∀ c' ∈ boundedRealZeroSet n d, c'.ofLp α₀ = 0 := by
    intro c' hc'
    have hhom0 : MvPolynomial.homogeneousComponent d (toMvPoly c') = 0 := by
      by_contra hne
      exact unbounded_of_homogeneousComponent_ne_zero hn hd (totalDegree_toMvPoly_le c') hne hc'.2
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α₀.1)) hhom0
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero] at hcoeff
    have hdeg : (Finsupp.equivFunOnFinite.symm α₀.1).degree = d := by
      rw [degree_equivFunOnFinite_symm]
      simp [α₀, α_fun]
    rw [if_pos hdeg, coeff_toMvPoly] at hcoeff
    exact hcoeff
  let c₁ : PolySpace n d := c + (δ / 4) • e₀
  let c₂ : PolySpace n d := c + (δ / 2) • e₀
  have hc₁_mem : c₁ ∈ boundedRealZeroSet n d := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : c₁ - c = (δ / 4) • e₀ := by simp [c₁]
    rw [this, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hc₂_mem : c₂ ∈ boundedRealZeroSet n d := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : c₂ - c = (δ / 2) • e₀ := by simp [c₂]
    rw [this, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have h1 := hcoeff_zero c₁ hc₁_mem
  have h2 := hcoeff_zero c₂ hc₂_mem
  have h1' : c.ofLp α₀ + δ / 4 = 0 := by
    simpa [c₁, e₀, EuclideanSpace.single, PiLp.single_apply] using h1
  have h2' : c.ofLp α₀ + δ / 2 = 0 := by
    simpa [c₂, e₀, EuclideanSpace.single, PiLp.single_apply] using h2
  linarith

end OMA.S_mo_371756.Proof

theorem OMA.solution : type_of% @OMA.S_mo_371756.main := by
  intro n d hn
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn1, hneven⟩
    have hn2 : 2 ≤ n := by omega
    have hodd : Odd d := Nat.not_even_iff_odd.mp hneven
    exact OMA.S_mo_371756.Proof.empty_interior_of_ge_two_and_odd hn2 hodd hne
  · rintro (rfl | hd)
    · exact OMA.S_mo_371756.Proof.nonempty_interior_of_n_eq_one
    · exact OMA.S_mo_371756.Proof.nonempty_interior_of_even hn hd
